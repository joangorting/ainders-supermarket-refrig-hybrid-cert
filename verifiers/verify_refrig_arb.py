#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""
Independent Validated-ODE, Dual-Backend Spectral, and 4-Cone Common-Lyapunov
Verifier (128-bit/160-bit C Arb via python-flint + 50-digit mpmath.iv).

Zero shared code with verify_refrig_interval.cpp. Zero AST assert statements.
Zero broad except Exception clauses. Zero external SDP solver dependency at verification
time (uses embedded deterministic Cholesky Lyapunov witness L_WITNESS_8X8 certified
rigorously in 160-bit Arb).
"""
import argparse
from fractions import Fraction
import hashlib
import json
import math
import pathlib
import sys
import time
import mpmath as mp
import numpy as np
from flint import acb, acb_mat, arb, arb_mat, ctx as flint_ctx


class VerificationError(RuntimeError):
    """Raised whenever any rigorous enclosure or spectral certificate fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)

from mpmath.libmp import (
    from_man_exp as _mp_from_man_exp,
    fzero as _mp_fzero,
    mpf_pos as _mp_pos,
    round_ceiling as _mp_rnd_up,
    round_floor as _mp_rnd_dn,
)


def _sync_mp_prec():
    mp.iv.dps = 50
    mp.mp.prec = mp.iv.prec


def validate_finite_interval(lo, hi, ctx="interval"):
    require(
        isinstance(lo, (int, float)) and not isinstance(lo, bool)
        and isinstance(hi, (int, float)) and not isinstance(hi, bool),
        f"{ctx}: non-numeric interval endpoints [{lo!r}, {hi!r}]",
    )
    lo_f = float(lo)
    hi_f = float(hi)
    require(math.isfinite(lo_f) and math.isfinite(hi_f) and lo_f <= hi_f, f"{ctx}: invalid interval [{lo_f}, {hi_f}]")
    return lo_f, hi_f


_MAX_F64 = sys.float_info.max
_MAX_F64_FRAC = Fraction.from_float(_MAX_F64)


def _exact_frac_to_f64_directed(q, round_up):
    """Exact subnormal- and overflow-safe directed conversion from Fraction to IEEE-754 binary64."""
    if q == 0:
        return 0.0
    if q > _MAX_F64_FRAC:
        return math.inf if round_up else _MAX_F64
    if q < -_MAX_F64_FRAC:
        return -_MAX_F64 if round_up else -math.inf
    f = float(q)
    qf = Fraction.from_float(f)
    if round_up:
        while qf < q:
            f = math.nextafter(f, math.inf)
            if not math.isfinite(f):
                return math.inf
            qf = Fraction.from_float(f)
    else:
        while qf > q:
            f = math.nextafter(f, -math.inf)
            if not math.isfinite(f):
                return -math.inf
            qf = Fraction.from_float(f)
    return f


def arb_lo_f(a):
    """Directed downward binary64 conversion of a flint.arb lower endpoint (subnormal-safe)."""
    if not isinstance(a, arb):
        a = arb(a)
    lo = a.lower()
    if lo.is_zero():
        return 0.0
    require(lo.is_finite(), f"arb_lo_f: non-finite lower endpoint {a}")
    return _exact_frac_to_f64_directed(_arb_end_to_frac(lo), False)


def arb_hi_f(a):
    """Directed upward binary64 conversion of a flint.arb upper endpoint (subnormal-safe)."""
    if not isinstance(a, arb):
        a = arb(a)
    hi = a.upper()
    if hi.is_zero():
        return 0.0
    require(hi.is_finite(), f"arb_hi_f: non-finite upper endpoint {a}")
    return _exact_frac_to_f64_directed(_arb_end_to_frac(hi), True)


def mp_lo_f(x):
    """Directed downward binary64 conversion of an mpmath.iv.mpf or mp.mpf (subnormal-safe)."""
    raw = x._mpi_[0] if hasattr(x, "_mpi_") else x._mpf_
    if raw[1] == 0:
        f0 = float(mp.mpf(raw))
        require(math.isfinite(f0), f"mp_lo_f: non-finite endpoint {x}")
        return 0.0
    return _exact_frac_to_f64_directed(_mpi_raw_to_frac(raw), False)


def mp_hi_f(x):
    """Directed upward binary64 conversion of an mpmath.iv.mpf or mp.mpf (subnormal-safe)."""
    raw = x._mpi_[1] if hasattr(x, "_mpi_") else x._mpf_
    if raw[1] == 0:
        f0 = float(mp.mpf(raw))
        require(math.isfinite(f0), f"mp_hi_f: non-finite endpoint {x}")
        return 0.0
    return _exact_frac_to_f64_directed(_mpi_raw_to_frac(raw), True)


ARB_TO_MP_IV_TRANSFERS = 0


def _mpi_raw_to_frac(raw):
    sign, man, exp, _bc = raw
    if man == 0:
        return Fraction(0)
    val = Fraction(man) * (Fraction(2) ** exp if exp >= 0 else Fraction(1, 2 ** (-exp)))
    return -val if sign else val


def _arb_end_to_frac(end_val):
    if end_val.is_zero():
        return Fraction(0)
    m, e = end_val.man_exp()
    mi, ei = int(m), int(e)
    return Fraction(mi) * (Fraction(2) ** ei if ei >= 0 else Fraction(1, 2 ** (-ei)))


def _check_strict_utf8_str(s, ctx="JSON"):
    try:
        s.encode("utf-8", errors="strict")
    except UnicodeEncodeError as exc:
        raise VerificationError(f"{ctx}: unpaired UTF-16 surrogate / invalid UTF-8 string") from exc


def _check_no_surrogates_obj(obj, ctx="JSON"):
    if isinstance(obj, str):
        _check_strict_utf8_str(obj, ctx)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _check_strict_utf8_str(k, ctx)
            _check_no_surrogates_obj(v, ctx)
    elif isinstance(obj, list):
        for item in obj:
            _check_no_surrogates_obj(item, ctx)


def json_loads_strict(text, ctx="JSON"):
    r"""Parse RFC 8259 JSON strictly: valid UTF-8 (no unpaired surrogates), no NaN/Infinity constants, no duplicate decoded keys."""
    if isinstance(text, (bytes, bytearray)):
        try:
            text = bytes(text).decode("utf-8", errors="strict")
        except UnicodeDecodeError as exc:
            raise VerificationError(f"{ctx}: invalid UTF-8 byte sequence") from exc
    require(isinstance(text, str), f"{ctx}: expected str or bytes JSON input")
    _check_strict_utf8_str(text, ctx)

    def _no_dup_pairs(pairs):
        obj = {}
        for k, v in pairs:
            _check_strict_utf8_str(k, ctx)
            if k in obj:
                raise VerificationError(f"{ctx}: duplicate JSON object key {k!r}")
            obj[k] = v
        return obj

    def _reject_nonfinite(tok):
        raise VerificationError(f"{ctx}: non-standard JSON constant {tok!r} is forbidden")

    try:
        parsed = json.loads(text, object_pairs_hook=_no_dup_pairs, parse_constant=_reject_nonfinite)
    except json.JSONDecodeError as exc:
        raise VerificationError(f"{ctx}: malformed JSON ({exc})") from exc
    _check_no_surrogates_obj(parsed, ctx)
    return parsed


def read_json_strict(path):
    p = pathlib.Path(path)
    return json_loads_strict(p.read_bytes(), ctx=str(p))


def parse_strict_number(val, ctx="number", require_positive=False):
    """Require an exact JSON number (int/float excluding bool, no string coercion) and finite binary64 value."""
    require(
        type(val) in (int, float),
        f"{ctx}: expected JSON number (int/float, not bool/str), got {type(val).__name__} ({val!r})",
    )
    xf = float(val)
    require(math.isfinite(xf), f"{ctx}: non-finite number {val!r}")
    if require_positive:
        require(xf > 0.0, f"{ctx}: expected strictly positive number, got {val!r}")
    return xf


def _to_exact_fraction(x):
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    xf = float(x)
    require(math.isfinite(xf), f"Non-finite endpoint for directed formatting: {x!r}")
    return Fraction.from_float(xf)


def _fmt_int_fixed(n, digits, show_plus=False):
    neg = n < 0
    an = -n if neg else n
    ds = str(an)
    if digits > 0:
        if len(ds) <= digits:
            ds = "0" * (digits + 1 - len(ds)) + ds
        body = f"{ds[:-digits]}.{ds[-digits:]}"
    else:
        body = ds
    if an == 0:
        return ("+" if show_plus else "") + body
    if neg:
        return "-" + body
    return ("+" if show_plus else "") + body


def fmt_ceil(x, digits, show_plus=False):
    q = _to_exact_fraction(x) * (10 ** digits)
    n = math.ceil(q)
    return _fmt_int_fixed(n, digits, show_plus=show_plus)


def fmt_floor(x, digits, show_plus=False):
    q = _to_exact_fraction(x) * (10 ** digits)
    n = math.floor(q)
    return _fmt_int_fixed(n, digits, show_plus=show_plus)


def _fmt_directed_sci(x, frac_digits, round_up, show_plus=False):
    q = _to_exact_fraction(x)
    if q == 0:
        z = "0" + (("." + "0" * frac_digits) if frac_digits > 0 else "") + "e+00"
        return ("+" if show_plus else "") + z
    neg = q < 0
    aq = -q if neg else q
    mag_up = (not round_up) if neg else round_up
    def _pow10_q(k):
        return Fraction(10) ** k if k >= 0 else Fraction(1, 10 ** (-k))
    bit_diff = aq.numerator.bit_length() - aq.denominator.bit_length()
    e10 = int(math.floor(bit_diff * math.log10(2.0)))
    # Exact rational exponent correction: enforce 10^e10 <= aq < 10^(e10+1) before directed scaling
    while aq < _pow10_q(e10):
        e10 -= 1
    while aq >= _pow10_q(e10 + 1):
        e10 += 1
    def _scale_int(exp10):
        sq = aq * _pow10_q(frac_digits - exp10)
        return math.ceil(sq) if mag_up else math.floor(sq)
    n = _scale_int(e10)
    ds = str(n)
    if len(ds) > frac_digits + 1:
        e10 += 1
        n = _scale_int(e10)
        ds = str(n)
    if len(ds) < frac_digits + 1:
        ds = "0" * (frac_digits + 1 - len(ds)) + ds
    mant = f"{ds[0]}.{ds[1:]}" if frac_digits > 0 else ds
    if n == 0:
        return ("+" if show_plus else "") + f"{mant}e+00"
    sgn = "-" if neg else ("+" if show_plus else "")
    return f"{sgn}{mant}e{e10:+03d}"


def fmt_ceil_sci(x, frac_digits, show_plus=False):
    return _fmt_directed_sci(x, frac_digits, True, show_plus=show_plus)


def fmt_floor_sci(x, frac_digits, show_plus=False):
    return _fmt_directed_sci(x, frac_digits, False, show_plus=show_plus)


def arb_to_mp_iv(a):
    """Lossless 169-bit directed outward conversion from flint.arb to mpmath.iv.mpf with live exact-Fraction check."""
    global ARB_TO_MP_IV_TRANSFERS
    if not isinstance(a, arb):
        a = arb(a)
    prec = mp.iv.prec
    lo = a.lower()
    hi = a.upper()
    require(lo.is_finite() and hi.is_finite(), f"arb_to_mp_iv: non-finite arb {a}")
    if lo.is_zero():
        lo_raw = _mp_fzero
    else:
        ml, el = lo.man_exp()
        lo_raw = _mp_from_man_exp(int(ml), int(el), prec, _mp_rnd_dn)
    if hi.is_zero():
        hi_raw = _mp_fzero
    else:
        mh, eh = hi.man_exp()
        hi_raw = _mp_from_man_exp(int(mh), int(eh), prec, _mp_rnd_up)
    require(
        _mpi_raw_to_frac(lo_raw) <= _arb_end_to_frac(lo) and _mpi_raw_to_frac(hi_raw) >= _arb_end_to_frac(hi),
        f"arb_to_mp_iv exact-Fraction outward containment failed for {a}",
    )
    ARB_TO_MP_IV_TRANSFERS += 1
    iv = mp.iv.mpf(0)
    iv._mpi_ = (lo_raw, hi_raw)
    return iv


def arb_gt(a, b):
    """Rigorous strict inequality a > b for flint.arb enclosures."""
    return (a - b).lower() > arb(0)


def arb_lt(a, b):
    """Rigorous strict inequality a < b for flint.arb enclosures."""
    return (b - a).lower() > arb(0)


def arb_max_ub(a, b):
    """Return an arb upper bound >= max(a.upper(), b.upper())."""
    ua = a.upper()
    ub = b.upper()
    return ua if ua >= ub else ub


def arb_min_lb(a, b):
    """Return an arb lower bound <= min(a.lower(), b.lower())."""
    la = a.lower()
    lb = b.lower()
    return la if la <= lb else lb


def parse_rat_exact(pair, ctx="rational"):
    require(
        isinstance(pair, (list, tuple)) and len(pair) == 2
        and type(pair[0]) is int and type(pair[1]) is int and pair[1] > 0,
        f"{ctx}: invalid exact integer rational pair {pair!r}",
    )
    return Fraction(pair[0], pair[1])


def rat_arb(pair, ctx="rational"):
    q = parse_rat_exact(pair, ctx)
    return arb(q.numerator) / arb(q.denominator)


def frac_to_arb(q):
    return arb(q.numerator) / arb(q.denominator)


def parse_valve_int(val, ctx="valve"):
    require(type(val) is int and val in (0, 1), f"{ctx}: valve state must be exact int 0 or 1, got {val!r}")
    return val


def validate_law_cfg_exact(lv, ctx="law"):
    require(isinstance(lv, dict), f"{ctx}: law must be a JSON object")
    ltype = lv.get("type")
    require(ltype in ("2lvl", "3lvl_mid"), f"{ctx}: unknown rack law type {ltype!r}")
    p_low_q = parse_rat_exact(lv.get("P_low"), f"{ctx}.P_low")
    p_mid_q = parse_rat_exact(lv.get("P_mid"), f"{ctx}.P_mid")
    p_high_q = parse_rat_exact(lv.get("P_high"), f"{ctx}.P_high")
    if ltype == "2lvl":
        require(p_low_q < p_high_q, f"{ctx}: 2lvl requires P_low < P_high, got {p_low_q} >= {p_high_q}")
    else:
        require(p_low_q < p_mid_q < p_high_q, f"{ctx}: 3lvl_mid requires P_low < P_mid < P_high, got {p_low_q}, {p_mid_q}, {p_high_q}")
    return (ltype, p_low_q, p_mid_q, p_high_q)


def is_admissible_comp_exact(cq, ltype):
    if ltype == "2lvl":
        return cq in (Fraction(1, 2), Fraction(1, 1))
    if ltype == "3lvl_mid":
        return cq in (Fraction(0, 1), Fraction(1, 2), Fraction(1, 1))
    return False


def make_params_from_cert(pdict):
    for pos_k in (
        "M_goods", "Cp_goods", "UA_ga", "M_wall", "Cp_wall", "UA_aw",
        "M_air", "Cp_air", "UA_wr_max", "M_ref_max", "tau_fill",
        "V_suc", "V_sl", "eta_vol", "Q_airload", "m_ref_const",
    ):
        q = parse_rat_exact(pdict[pos_k], f"parameters.{pos_k}")
        require(q > 0, f"parameters.{pos_k} must be strictly positive, got {q}")
    M_goods = rat_arb(pdict["M_goods"])
    Cp_goods = rat_arb(pdict["Cp_goods"])
    UA_ga = rat_arb(pdict["UA_ga"])
    M_wall = rat_arb(pdict["M_wall"])
    Cp_wall = rat_arb(pdict["Cp_wall"])
    UA_aw = rat_arb(pdict["UA_aw"])
    M_air = rat_arb(pdict["M_air"])
    Cp_air = rat_arb(pdict["Cp_air"])
    UA_wr_max = rat_arb(pdict["UA_wr_max"])
    M_ref_max = rat_arb(pdict["M_ref_max"])
    tau_fill = rat_arb(pdict["tau_fill"])
    V_suc = rat_arb(pdict["V_suc"])
    V_sl = rat_arb(pdict["V_sl"])
    eta_vol = rat_arb(pdict["eta_vol"])
    Q_airload = rat_arb(pdict["Q_airload"])
    m_ref_const = rat_arb(pdict["m_ref_const"])
    return {
        "UA_ga": UA_ga,
        "UA_aw": UA_aw,
        "inv_MgCg": arb(1) / (M_goods * Cp_goods),
        "inv_MwCw": arb(1) / (M_wall * Cp_wall),
        "inv_MaCa": arb(1) / (M_air * Cp_air),
        "k_wr": UA_wr_max / M_ref_max,
        "M_ref_max": M_ref_max,
        "inv_tau": arb(1) / tau_fill,
        "V_suc": V_suc,
        "V_sl": V_sl,
        "eta_vol": eta_vol,
        "Q_airload": Q_airload,
        "m_ref_const": m_ref_const,
        "c_Te2": rat_arb(pdict["c_Te2"]),
        "c_Te1": rat_arb(pdict["c_Te1"]),
        "c_Te0": rat_arb(pdict["c_Te0"]),
        "c_dh2": rat_arb(pdict["c_dh2"]),
        "c_dh1": rat_arb(pdict["c_dh1"]),
        "c_dh0": rat_arb(pdict["c_dh0"]),
        "c_rh1": rat_arb(pdict["c_rh1"]),
        "c_rh0": rat_arb(pdict["c_rh0"]),
        "c_dr3": rat_arb(pdict["c_dr3"]),
        "c_dr2": rat_arb(pdict["c_dr2"]),
        "c_dr1": rat_arb(pdict["c_dr1"]),
        "c_dr0": rat_arb(pdict["c_dr0"]),
        "c_fp3": rat_arb(pdict["c_fp3"]),
        "c_fp2": rat_arb(pdict["c_fp2"]),
        "c_fp1": rat_arb(pdict["c_fp1"]),
        "c_fp0": rat_arb(pdict["c_fp0"]),
    }


# Exact rational physical parameters (ECC 2007 / MINTOC / AAU-Danfoss Day scenario)
def make_params():
    M_goods = arb(200)
    Cp_goods = arb(1000)
    UA_ga = arb(300)
    M_wall = arb(260)
    Cp_wall = arb(385)
    UA_aw = arb(500)
    M_air = arb(50)
    Cp_air = arb(1000)
    UA_wr_max = arb(4000)
    M_ref_max = arb(1)
    tau_fill = arb(40)
    V_suc = arb(5)
    V_sl = arb(8) / arb(100)
    eta_vol = arb(81) / arb(100)
    Q_airload = arb(3000)
    m_ref_const = arb(2) / arb(10)
    return {
        "UA_ga": UA_ga,
        "UA_aw": UA_aw,
        "inv_MgCg": arb(1) / (M_goods * Cp_goods),
        "inv_MwCw": arb(1) / (M_wall * Cp_wall),
        "inv_MaCa": arb(1) / (M_air * Cp_air),
        "k_wr": UA_wr_max / M_ref_max,
        "M_ref_max": M_ref_max,
        "inv_tau": arb(1) / tau_fill,
        "V_suc": V_suc,
        "V_sl": V_sl,
        "eta_vol": eta_vol,
        "Q_airload": Q_airload,
        "m_ref_const": m_ref_const,
        "c_Te2": arb(-43544) / arb(10000),
        "c_Te1": arb(292240) / arb(10000),
        "c_Te0": arb(-512005) / arb(10000),
        "c_dh2": arb(2170),
        "c_dh1": arb(-17040),
        "c_dh0": arb(229880),
        "c_rh1": arb(46073) / arb(10000),
        "c_rh0": arb(3798) / arb(10000),
        "c_dr3": arb(-329) / arb(10000),
        "c_dr2": arb(2161) / arb(10000),
        "c_dr1": arb(-4742) / arb(10000),
        "c_dr0": arb(54817) / arb(10000),
        "c_fp3": arb(2650),
        "c_fp2": arb(-43460),
        "c_fp1": arb(249230),
        "c_fp0": arb(121890),
    }


def arb_power_W(P, comp, par):
    fp = ((par["c_fp3"] * P + par["c_fp2"]) * P + par["c_fp1"]) * P + par["c_fp0"]
    return arb(comp) * par["eta_vol"] * par["V_sl"] * fp


def arb_eval_f_J(x, u0, u1, comp, par):
    P = x[0]
    P2 = P * P
    P3 = P2 * P
    Te = par["c_Te2"] * P2 + par["c_Te1"] * P + par["c_Te0"]
    dTe = arb(2) * par["c_Te2"] * P + par["c_Te1"]
    dh = par["c_dh2"] * P2 + par["c_dh1"] * P + par["c_dh0"]
    ddh = arb(2) * par["c_dh2"] * P + par["c_dh1"]
    rho = par["c_rh1"] * P + par["c_rh0"]
    dr = par["c_dr3"] * P3 + par["c_dr2"] * P2 + par["c_dr1"] * P + par["c_dr0"]
    ddr = arb(3) * par["c_dr3"] * P2 + arb(2) * par["c_dr2"] * P + par["c_dr1"]
    require(not dh.contains(0) and not dr.contains(0), "Singularity in dh or dr")

    inv_dh = arb(1) / dh
    inv_dh2 = inv_dh * inv_dh
    den = par["V_suc"] * dr
    inv_den = arb(1) / den

    f = [arb(0)] * 9
    J = arb_mat(9, 9)
    m_in = arb(0)
    dm_in_dP = arb(0)
    UA_ga = par["UA_ga"]
    UA_aw = par["UA_aw"]
    k_wr = par["k_wr"]
    inv_MgCg = par["inv_MgCg"]
    inv_MwCw = par["inv_MwCw"]
    inv_MaCa = par["inv_MaCa"]
    inv_tau = par["inv_tau"]

    for c_idx, u in enumerate((u0, u1)):
        b = 1 + 4 * c_idx
        Tg, Tw, Ta, mr = x[b], x[b + 1], x[b + 2], x[b + 3]
        Qga = UA_ga * (Tg - Ta)
        Qaw = UA_aw * (Ta - Tw)
        dT = Tw - Te
        Qe = k_wr * mr * dT
        mi = Qe * inv_dh
        dQe_dP = -k_wr * mr * dTe
        dQe_dTw = k_wr * mr
        dQe_dmr = k_wr * dT
        dmi_dP = (dQe_dP * dh - Qe * ddh) * inv_dh2
        dmi_dTw = dQe_dTw * inv_dh
        dmi_dmr = dQe_dmr * inv_dh
        m_in = m_in + mi
        dm_in_dP = dm_in_dP + dmi_dP

        f[b] = -Qga * inv_MgCg
        f[b + 1] = (Qaw - Qe) * inv_MwCw
        f[b + 2] = (Qga + par["Q_airload"] - Qaw) * inv_MaCa
        J[b, b] = -UA_ga * inv_MgCg
        J[b, b + 2] = UA_ga * inv_MgCg
        J[b + 1, 0] = -dQe_dP * inv_MwCw
        J[b + 1, b + 1] = (-UA_aw - dQe_dTw) * inv_MwCw
        J[b + 1, b + 2] = UA_aw * inv_MwCw
        J[b + 1, b + 3] = -dQe_dmr * inv_MwCw
        J[b + 2, b] = UA_ga * inv_MaCa
        J[b + 2, b + 1] = UA_aw * inv_MaCa
        J[b + 2, b + 2] = -(UA_ga + UA_aw) * inv_MaCa
        if u == 1:
            f[b + 3] = (par["M_ref_max"] - mr) * inv_tau
            J[b + 3, b + 3] = -inv_tau
        else:
            f[b + 3] = -mi
            J[b + 3, 0] = -dmi_dP
            J[b + 3, b + 1] = -dmi_dTw
            J[b + 3, b + 3] = -dmi_dmr
        J[0, b + 1] = dmi_dTw * inv_den
        J[0, b + 3] = dmi_dmr * inv_den

    V_comp = arb(comp) * par["eta_vol"] * par["V_sl"]
    num = m_in + par["m_ref_const"] - V_comp * rho
    f[0] = num * inv_den
    dnum_dP = dm_in_dP - V_comp * par["c_rh1"]
    dden_dP = par["V_suc"] * ddr
    J[0, 0] = (dnum_dP * den - num * dden_dP) / (den * den)
    return f, J


def jmul(a, b, deg):
    out = [arb(0)] * (deg + 1)
    for k in range(deg + 1):
        s = arb(0)
        for i in range(k + 1):
            s = s + a[i] * b[k - i]
        out[k] = s
    return out


def jdiv(a, b, deg):
    require(not b[0].contains(0), "Division by jet containing zero")
    out = [arb(0)] * (deg + 1)
    inv_b0 = arb(1) / b[0]
    for k in range(deg + 1):
        s = a[k]
        for i in range(1, k + 1):
            s = s - b[i] * out[k - i]
        out[k] = s * inv_b0
    return out


def arb_taylor_ode(x0, u0, u1, comp, deg, par):
    x = [[x0[i]] + [arb(0)] * deg for i in range(9)]
    V_comp = arb(comp) * par["eta_vol"] * par["V_sl"]
    UA_ga = par["UA_ga"]
    UA_aw = par["UA_aw"]
    k_wr = par["k_wr"]
    for k in range(deg):
        P = x[0][: k + 1]
        P2 = jmul(P, P, k)
        P3 = jmul(P2, P, k)
        Te = [par["c_Te2"] * P2[m] + par["c_Te1"] * P[m] + (par["c_Te0"] if m == 0 else arb(0)) for m in range(k + 1)]
        dh = [par["c_dh2"] * P2[m] + par["c_dh1"] * P[m] + (par["c_dh0"] if m == 0 else arb(0)) for m in range(k + 1)]
        rho = [par["c_rh1"] * P[m] + (par["c_rh0"] if m == 0 else arb(0)) for m in range(k + 1)]
        dr = [
            par["c_dr3"] * P3[m]
            + par["c_dr2"] * P2[m]
            + par["c_dr1"] * P[m]
            + (par["c_dr0"] if m == 0 else arb(0))
            for m in range(k + 1)
        ]
        m_in = [arb(0)] * (k + 1)
        inv_kp1 = arb(1) / arb(k + 1)
        for c_idx, u in enumerate((u0, u1)):
            b = 1 + 4 * c_idx
            Qga_k = UA_ga * (x[b][k] - x[b + 2][k])
            Qaw_k = UA_aw * (x[b + 2][k] - x[b + 1][k])
            dT = [x[b + 1][m] - Te[m] for m in range(k + 1)]
            Qe = [k_wr * v for v in jmul(x[b + 3][: k + 1], dT, k)]
            mi = jdiv(Qe, dh, k)
            for m in range(k + 1):
                m_in[m] = m_in[m] + mi[m]
            x[b][k + 1] = (-Qga_k * par["inv_MgCg"]) * inv_kp1
            x[b + 1][k + 1] = ((Qaw_k - Qe[k]) * par["inv_MwCw"]) * inv_kp1
            x[b + 2][k + 1] = ((Qga_k + (par["Q_airload"] if k == 0 else arb(0)) - Qaw_k) * par["inv_MaCa"]) * inv_kp1
            if u == 1:
                x[b + 3][k + 1] = (((par["M_ref_max"] if k == 0 else arb(0)) - x[b + 3][k]) * par["inv_tau"]) * inv_kp1
            else:
                x[b + 3][k + 1] = (-mi[k]) * inv_kp1
        num = [m_in[m] + (par["m_ref_const"] if m == 0 else arb(0)) - V_comp * rho[m] for m in range(k + 1)]
        den = [par["V_suc"] * dr[m] for m in range(k + 1)]
        f0 = jdiv(num, den, k)
        x[0][k + 1] = f0[k] * inv_kp1
    return x


def arb_taylor_jacobian(xj, u0, u1, comp, deg, par):
    z = [arb(0)] * (deg + 1)
    Jj = [[z for _ in range(9)] for _ in range(9)]
    P = xj[0][: deg + 1]
    P2 = jmul(P, P, deg)
    P3 = jmul(P2, P, deg)
    Te = [par["c_Te2"] * P2[m] + par["c_Te1"] * P[m] + (par["c_Te0"] if m == 0 else arb(0)) for m in range(deg + 1)]
    dTe = [arb(2) * par["c_Te2"] * P[m] + (par["c_Te1"] if m == 0 else arb(0)) for m in range(deg + 1)]
    dh = [par["c_dh2"] * P2[m] + par["c_dh1"] * P[m] + (par["c_dh0"] if m == 0 else arb(0)) for m in range(deg + 1)]
    ddh = [arb(2) * par["c_dh2"] * P[m] + (par["c_dh1"] if m == 0 else arb(0)) for m in range(deg + 1)]
    rho = [par["c_rh1"] * P[m] + (par["c_rh0"] if m == 0 else arb(0)) for m in range(deg + 1)]
    dr = [
        par["c_dr3"] * P3[m]
        + par["c_dr2"] * P2[m]
        + par["c_dr1"] * P[m]
        + (par["c_dr0"] if m == 0 else arb(0))
        for m in range(deg + 1)
    ]
    ddr = [arb(3) * par["c_dr3"] * P2[m] + arb(2) * par["c_dr2"] * P[m] + (par["c_dr1"] if m == 0 else arb(0)) for m in range(deg + 1)]
    one = [arb(1)] + [arb(0)] * deg
    inv_dh = jdiv(one, dh, deg)
    inv_dh2 = jmul(inv_dh, inv_dh, deg)
    den = [par["V_suc"] * dr[m] for m in range(deg + 1)]
    inv_den = jdiv(one, den, deg)
    inv_den2 = jmul(inv_den, inv_den, deg)

    m_in = [arb(0)] * (deg + 1)
    dm_in_dP = [arb(0)] * (deg + 1)
    UA_ga = par["UA_ga"]
    UA_aw = par["UA_aw"]
    k_wr = par["k_wr"]

    def cjet(val):
        return [val] + [arb(0)] * deg

    for c_idx, u in enumerate((u0, u1)):
        b = 1 + 4 * c_idx
        Tw = xj[b + 1][: deg + 1]
        mr = xj[b + 3][: deg + 1]
        dT = [Tw[m] - Te[m] for m in range(deg + 1)]
        Qe = [k_wr * v for v in jmul(mr, dT, deg)]
        mi = jmul(Qe, inv_dh, deg)
        dQe_dP = [-k_wr * v for v in jmul(mr, dTe, deg)]
        dQe_dTw = [k_wr * v for v in mr]
        dQe_dmr = [k_wr * v for v in dT]
        t_num = [jmul(dQe_dP, dh, deg)[m] - jmul(Qe, ddh, deg)[m] for m in range(deg + 1)]
        dmi_dP = jmul(t_num, inv_dh2, deg)
        dmi_dTw = jmul(dQe_dTw, inv_dh, deg)
        dmi_dmr = jmul(dQe_dmr, inv_dh, deg)
        for m in range(deg + 1):
            m_in[m] = m_in[m] + mi[m]
            dm_in_dP[m] = dm_in_dP[m] + dmi_dP[m]

        Jj[b][b] = cjet(-UA_ga * par["inv_MgCg"])
        Jj[b][b + 2] = cjet(UA_ga * par["inv_MgCg"])
        Jj[b + 1][0] = [-par["inv_MwCw"] * v for v in dQe_dP]
        Jj[b + 1][b + 1] = [par["inv_MwCw"] * ((-UA_aw if m == 0 else arb(0)) - dQe_dTw[m]) for m in range(deg + 1)]
        Jj[b + 1][b + 2] = cjet(UA_aw * par["inv_MwCw"])
        Jj[b + 1][b + 3] = [-par["inv_MwCw"] * v for v in dQe_dmr]
        Jj[b + 2][b] = cjet(UA_ga * par["inv_MaCa"])
        Jj[b + 2][b + 1] = cjet(UA_aw * par["inv_MaCa"])
        Jj[b + 2][b + 2] = cjet(-(UA_ga + UA_aw) * par["inv_MaCa"])
        if u == 1:
            Jj[b + 3][b + 3] = cjet(-par["inv_tau"])
        else:
            Jj[b + 3][0] = [-v for v in dmi_dP]
            Jj[b + 3][b + 1] = [-v for v in dmi_dTw]
            Jj[b + 3][b + 3] = [-v for v in dmi_dmr]
        Jj[0][b + 1] = jmul(dmi_dTw, inv_den, deg)
        Jj[0][b + 3] = jmul(dmi_dmr, inv_den, deg)

    V_comp = arb(comp) * par["eta_vol"] * par["V_sl"]
    num = [m_in[m] + (par["m_ref_const"] if m == 0 else arb(0)) - V_comp * rho[m] for m in range(deg + 1)]
    dnum_dP = [dm_in_dP[m] - (V_comp * par["c_rh1"] if m == 0 else arb(0)) for m in range(deg + 1)]
    dden_dP = [par["V_suc"] * ddr[m] for m in range(deg + 1)]
    t0 = [jmul(dnum_dP, den, deg)[m] - jmul(num, dden_dP, deg)[m] for m in range(deg + 1)]
    Jj[0][0] = jmul(t0, inv_den2, deg)
    return Jj


def arb_subset(a, b):
    return bool(b.contains(a))


def arb_rough_enclosure(x0, u0, u1, comp, h_arb, par):
    f0, _ = arb_eval_f_J(x0, u0, u1, comp, par)
    H = arb(0).union(h_arb)
    Y = []
    for i in range(9):
        st = H * f0[i]
        r = max(1e-12, 2.0 * float(st.rad()) + 0.1 * float(abs(st).upper()))
        Y.append(x0[i] + st + arb(0, r))
    for _ in range(25):
        fY, _ = arb_eval_f_J(Y, u0, u1, comp, par)
        Ynew = [x0[i] + H * fY[i] for i in range(9)]
        if all(arb_subset(Ynew[i], Y[i]) for i in range(9)):
            return Ynew
        for i in range(9):
            rad = float(Ynew[i].rad())
            Y[i] = Y[i].union(arb(Ynew[i].mid(), 1.5 * rad + 1e-12))
    raise VerificationError("Arb Picard rough_enclosure failed")


def arb_eval_jet(xj, deg, h_arb, yrj):
    hp = [arb(1)]
    for _ in range(deg + 1):
        hp.append(hp[-1] * h_arb)
    out = []
    for i in range(9):
        s = arb(0)
        for k in range(deg + 1):
            s = s + xj[i][k] * hp[k]
        s = s + yrj[i][deg + 1] * hp[deg + 1]
        out.append(s)
    return out


def arb_step_var_taylor5(xb, Yb, u0, u1, comp, H_eval, h_max, par):
    xj = arb_taylor_ode(xb, u0, u1, comp, 5, par)
    yj = arb_taylor_ode(Yb, u0, u1, comp, 5, par)
    Jj = arb_taylor_jacobian(xj, u0, u1, comp, 4, par)
    Jrj = arb_taylor_jacobian(yj, u0, u1, comp, 5, par)

    V = [arb_mat(9, 9) for _ in range(6)]
    for i in range(9):
        V[0][i, i] = arb(1)
    for k in range(5):
        inv_kp1 = arb(1) / arb(k + 1)
        for i in range(9):
            for j in range(9):
                s = arb(0)
                for m in range(k + 1):
                    for l in range(9):
                        s = s + Jj[i][l][m] * V[k - m][l, j]
                V[k + 1][i, j] = s * inv_kp1

    row_sums = []
    for i in range(9):
        rs = arb(0)
        for j in range(9):
            rs = rs + abs(Jrj[i][j][0])
        row_sums.append(rs)
    normJ = arb(0)
    for rs in row_sums:
        normJ = arb_max_ub(normJ, rs)
    alpha = arb(h_max) * normJ
    require(arb_lt(alpha, arb(1) / arb(2)), f"alpha={arb_hi_f(alpha)} >= 0.5 in Arb variational step")
    Bv = arb(1) / (arb(1) - alpha)

    Vr = [arb_mat(9, 9) for _ in range(7)]
    for i in range(9):
        d = arb(h_max) * row_sums[i] * Bv
        d_ball = arb(0, d.upper())
        for j in range(9):
            Vr[0][i, j] = (arb(1) if i == j else arb(0)) + d_ball
    for k in range(6):
        inv_kp1 = arb(1) / arb(k + 1)
        for i in range(9):
            for j in range(9):
                s = arb(0)
                for m in range(k + 1):
                    for l in range(9):
                        s = s + Jrj[i][l][m] * Vr[k - m][l, j]
                Vr[k + 1][i, j] = s * inv_kp1

    hp = [arb(1)]
    for _ in range(6):
        hp.append(hp[-1] * H_eval)
    E = arb_mat(9, 9)
    for i in range(9):
        for j in range(9):
            s = arb(0)
            for k in range(6):
                s = s + V[k][i, j] * hp[k]
            s = s + Vr[6][i, j] * hp[6]
            E[i, j] = s
    return E


class ArbLohner:
    def __init__(self, xc, r0):
        self.xc = list(xc)
        self.r0 = list(r0)
        self.rem = [arb(0)] * 9
        self.M = arb_mat(9, 9)
        for i in range(9):
            self.M[i, i] = arb(1)

    def copy(self):
        c = ArbLohner(self.xc, self.r0)
        c.rem = list(self.rem)
        c.M = arb_mat(self.M)
        return c

    def box(self):
        out = []
        for i in range(9):
            s = self.xc[i] + self.rem[i]
            for j in range(9):
                s = s + self.M[i, j] * self.r0[j]
            out.append(s)
        return out


def arb_lohner_step(st, u0, u1, comp, h_arb, par):
    Yc = arb_rough_enclosure(st.xc, u0, u1, comp, h_arb, par)
    jc = arb_taylor_ode(st.xc, u0, u1, comp, 5, par)
    jyc = arb_taylor_ode(Yc, u0, u1, comp, 6, par)
    xc_next = arb_eval_jet(jc, 5, h_arb, jyc)

    xb = st.box()
    Y_tube = arb_rough_enclosure(xb, u0, u1, comp, h_arb, par)
    E = arb_step_var_taylor5(xb, Y_tube, u0, u1, comp, h_arb, h_arb, par)

    M_new = E * st.M
    rem_new = [arb(0)] * 9
    for i in range(9):
        s = arb(0)
        for j in range(9):
            s = s + E[i, j] * st.rem[j]
        m = arb(xc_next[i].mid())
        st.xc[i] = m
        rem_new[i] = s + (xc_next[i] - m)
    st.M = M_new
    st.rem = rem_new
    return Y_tube


def active_guards_exact(u0, u1, comp_q, law_type, P_low_q, P_mid_q, P_high_q, sym_mode=False):
    gs = [("u0_off", 3, Fraction(2, 1), -1) if u0 == 1 else ("u0_on", 3, Fraction(5, 1), +1)]
    if not sym_mode:
        gs.append(("u1_off", 7, Fraction(2, 1), -1) if u1 == 1 else ("u1_on", 7, Fraction(5, 1), +1))
    if law_type == "2lvl":
        if comp_q == Fraction(1, 2):
            gs.append(("c_100", 0, P_high_q, +1))
        elif comp_q == Fraction(1, 1):
            gs.append(("c_50", 0, P_low_q, -1))
    elif law_type == "3lvl_mid":
        if comp_q == Fraction(1, 2):
            gs.append(("c_100", 0, P_high_q, +1))
            gs.append(("c_0", 0, P_low_q, -1))
        elif comp_q == Fraction(1, 1):
            gs.append(("c_50_dn", 0, P_mid_q, -1))
        elif comp_q == Fraction(0, 1):
            gs.append(("c_50_up", 0, P_mid_q, +1))
    else:
        raise VerificationError(f"Unknown rack law type: {law_type!r}")
    return gs


def active_guards_arb(u0, u1, comp_q, law_type, P_low_q, P_mid_q, P_high_q, sym_mode=False):
    if not isinstance(comp_q, Fraction):
        comp_q = Fraction(comp_q).limit_denominator(16)
    gs_q = active_guards_exact(u0, u1, comp_q, law_type, P_low_q, P_mid_q, P_high_q, sym_mode=sym_mode)
    return [(nm, idx, frac_to_arb(thr_q), d) for (nm, idx, thr_q, d) in gs_q]


def strictly_before_arb(x_a, thr_a, d):
    return (x_a.upper() < thr_a.lower()) if d > 0 else (x_a.lower() > thr_a.upper())


def strictly_past_arb(x_a, thr_a, d):
    return (x_a.lower() > thr_a.upper()) if d > 0 else (x_a.upper() < thr_a.lower())


def expected_next_mode_exact(u0, u1, comp_q, g_idx, g_thr_q, g_dir, law_cfg_q, sym_uoff=False):
    law_type, P_low_q, P_mid_q, P_high_q = law_cfg_q
    if g_idx == 3:
        if g_dir == -1 and u0 == 1 and g_thr_q == Fraction(2, 1):
            return (0, 0 if sym_uoff else u1, comp_q)
        if g_dir == +1 and u0 == 0 and g_thr_q == Fraction(5, 1):
            return (1, 1 if sym_uoff else u1, comp_q)
        return None
    if g_idx == 7:
        if g_dir == -1 and u1 == 1 and g_thr_q == Fraction(2, 1):
            return (u0, 0, comp_q)
        if g_dir == +1 and u1 == 0 and g_thr_q == Fraction(5, 1):
            return (u0, 1, comp_q)
        return None
    if g_idx == 0:
        if law_type == "2lvl":
            if comp_q == Fraction(1, 2) and g_dir == +1 and g_thr_q == P_high_q:
                return (u0, u1, Fraction(1, 1))
            if comp_q == Fraction(1, 1) and g_dir == -1 and g_thr_q == P_low_q:
                return (u0, u1, Fraction(1, 2))
        elif law_type == "3lvl_mid":
            if comp_q == Fraction(1, 2) and g_dir == +1 and g_thr_q == P_high_q:
                return (u0, u1, Fraction(1, 1))
            if comp_q == Fraction(1, 2) and g_dir == -1 and g_thr_q == P_low_q:
                return (u0, u1, Fraction(0, 1))
            if comp_q == Fraction(1, 1) and g_dir == -1 and g_thr_q == P_mid_q:
                return (u0, u1, Fraction(1, 2))
            if comp_q == Fraction(0, 1) and g_dir == +1 and g_thr_q == P_mid_q:
                return (u0, u1, Fraction(1, 2))
    return None


def validate_itinerary_8d_arb(arcs, law_cfg_q, swap_end):
    require(len(arcs) > 0, "Empty 8D hybrid itinerary")
    law_type, P_low_q, P_mid_q, P_high_q = law_cfg_q
    require(law_type in ("2lvl", "3lvl_mid"), f"Unknown rack law type: {law_type!r}")
    for k, arc in enumerate(arcs):
        u0, u1, c_q = arc[0], arc[1], arc[2]
        require(u0 in (0, 1) and u1 in (0, 1), f"Arc {k+1}: invalid valve states ({u0},{u1})")
        require(is_admissible_comp_exact(c_q, law_type), f"Arc {k+1}: inadmissible compressor capacity {c_q} for {law_type}")
        u0_n, u1_n, c_nq = arc[3], arc[4], arc[5]
        require(u0_n in (0, 1) and u1_n in (0, 1), f"Arc {k+1}: invalid next valve states ({u0_n},{u1_n})")
        require(is_admissible_comp_exact(c_nq, law_type), f"Arc {k+1}: inadmissible next compressor capacity {c_nq} for {law_type}")
        t_name, t_idx, t_thr_q, t_dir = arc[6]
        sym_uoff = arc[7]
        require(sym_uoff is False, f"Arc {k+1} ({t_name}): simultaneous_u_off must be false on 8D non-synchronous itinerary")
        all_gs_q = active_guards_exact(u0, u1, c_q, law_type, P_low_q, P_mid_q, P_high_q, sym_mode=False)
        require(
            any(idx == t_idx and d == t_dir and thr_q == t_thr_q for (_, idx, thr_q, d) in all_gs_q),
            f"Arc {k+1} ({t_name}): exact target guard/threshold {t_thr_q} not active in mode ({u0},{u1},{c_q})",
        )
        nxt = expected_next_mode_exact(u0, u1, c_q, t_idx, t_thr_q, t_dir, law_cfg_q, sym_uoff=False)
        require(nxt is not None, f"Arc {k+1} ({t_name}): invalid physical transition")
        require((u0_n, u1_n, c_nq) == nxt, f"Arc {k+1} ({t_name}): next mode mismatch {(u0_n, u1_n, c_nq)} != {nxt}")
        if k + 1 < len(arcs):
            nu0, nu1, nc_q = arcs[k + 1][0], arcs[k + 1][1], arcs[k + 1][2]
            require((nu0, nu1, nc_q) == nxt, f"Arc {k+1}->{k+2}: mode continuity violation {(nu0, nu1, nc_q)} != {nxt}")
        else:
            exp_idx = 7 if swap_end else 3
            require(
                t_idx == exp_idx and t_dir == +1 and t_thr_q == Fraction(5, 1),
                f"Terminal arc {k+1} does not close onto Sigma_max (idx={t_idx}, dir={t_dir}, thr={t_thr_q})",
            )
            end_mode = (nxt[1], nxt[0], nxt[2]) if swap_end else nxt
            init_mode = (arcs[0][0], arcs[0][1], arcs[0][2])
            require(end_mode == init_mode, f"Itinerary mode wrap violation: {end_mode} != {init_mode}")
    # Primitive single-cycle valve uniqueness (including swap-expanded second half when swap_end=True)
    open0 = close0 = open1 = close1 = 0
    for arc in arcs:
        _, gidx, _, gdir = arc[6]
        if gidx == 3 and gdir == +1:
            open0 += 1
        elif gidx == 3 and gdir == -1:
            close0 += 1
        elif gidx == 7 and gdir == +1:
            open1 += 1
        elif gidx == 7 and gdir == -1:
            close1 += 1
        if swap_end:
            sidx = 7 if gidx == 3 else (3 if gidx == 7 else gidx)
            if sidx == 3 and gdir == +1:
                open0 += 1
            elif sidx == 3 and gdir == -1:
                close0 += 1
            elif sidx == 7 and gdir == +1:
                open1 += 1
            elif sidx == 7 and gdir == -1:
                close1 += 1
    require(
        open0 == 1 and close0 == 1 and open1 == 1 and close1 == 1,
        f"8D primitive cycle requires exactly 1 open & 1 close per physical valve (got open0={open0}, close0={close0}, open1={open1}, close1={close1})",
    )


def validate_itinerary_sync_arb(arcs, law_cfg_q, c_init_q):
    require(len(arcs) > 0, "Empty synchronous hybrid itinerary")
    law_type, P_low_q, P_mid_q, P_high_q = law_cfg_q
    require(law_type in ("2lvl", "3lvl_mid"), f"Unknown rack law type: {law_type!r}")
    require(is_admissible_comp_exact(c_init_q, law_type), f"Inadmissible initial compressor capacity {c_init_q} for {law_type}")
    require(arcs[0][0] == 1 and arcs[0][1] == 1 and arcs[0][2] == c_init_q,
            "Synchronous itinerary must start with (u0=1, u1=1, c=c_init)")
    uoff_count = 0
    for k, arc in enumerate(arcs):
        u0, u1, c_q = arc[0], arc[1], arc[2]
        require(u0 in (0, 1) and u1 in (0, 1) and u0 == u1, f"Sync arc {k+1}: invalid or asymmetric valves ({u0},{u1})")
        require(is_admissible_comp_exact(c_q, law_type), f"Sync arc {k+1}: inadmissible compressor capacity {c_q}")
        u0_n, u1_n, c_nq = arc[3], arc[4], arc[5]
        require(u0_n in (0, 1) and u1_n in (0, 1), f"Sync arc {k+1}: invalid next valves ({u0_n},{u1_n})")
        require(is_admissible_comp_exact(c_nq, law_type), f"Sync arc {k+1}: inadmissible next compressor capacity {c_nq}")
        t_name, t_idx, t_thr_q, t_dir = arc[6]
        sym_uoff = arc[7]
        all_gs_q = active_guards_exact(u0, u1, c_q, law_type, P_low_q, P_mid_q, P_high_q, sym_mode=True)
        require(
            any(idx == t_idx and d == t_dir and thr_q == t_thr_q for (_, idx, thr_q, d) in all_gs_q),
            f"Sync arc {k+1} ({t_name}): exact target guard/threshold {t_thr_q} not active",
        )
        is_uoff = (t_idx == 3 and t_dir == -1 and t_thr_q == Fraction(2, 1))
        require(sym_uoff is is_uoff, f"Sync arc {k+1}: simultaneous_u_off flag mismatch")
        if is_uoff:
            uoff_count += 1
        nxt = expected_next_mode_exact(u0, u1, c_q, t_idx, t_thr_q, t_dir, law_cfg_q, sym_uoff=True)
        require(nxt is not None, f"Sync arc {k+1}: invalid transition")
        require((u0_n, u1_n, c_nq) == nxt, f"Sync arc {k+1}: declared next mode mismatch {(u0_n,u1_n,c_nq)} != {nxt}")
        if k + 1 < len(arcs):
            require((arcs[k + 1][0], arcs[k + 1][1], arcs[k + 1][2]) == nxt,
                    f"Sync arc {k+1}->{k+2}: mode continuity violation")
        else:
            require(t_idx == 3 and t_dir == +1 and t_thr_q == Fraction(5, 1),
                    f"Sync terminal arc {k+1} does not close onto Ta1=5 up")
            require(nxt == (1, 1, c_init_q), f"Sync terminal mode wrap mismatch: {nxt} != (1, 1, {c_init_q})")
    uon_count = sum(1 for a in arcs if a[6][1] == 3 and a[6][3] == +1 and a[6][2] == Fraction(5, 1))
    require(uoff_count == 1 and uon_count == 1, f"Sync primitive cycle requires 1 open & 1 close, got uon={uon_count}, uoff={uoff_count}")


def check_other_guards_arb(Y, all_gs, t_idx, t_dir):
    min_m = arb(10**9)
    for (nm, idx, thr, d) in all_gs:
        if idx == t_idx and d == t_dir:
            continue
        m_iv = (thr - Y[idx]) if d > 0 else (Y[idx] - thr)
        m_lb = m_iv.lower()
        require(m_lb > arb(0), f"Arb GUARD VIOLATION: {nm} touched (margin={arb_lo_f(m_lb):.3e})")
        min_m = arb_min_lb(min_m, m_lb)
    return min_m


def accum_closed_mass_arb(Y, u0, u1, dt_a, par, min_dT, D_acc, Ton_acc):
    Te = (par["c_Te2"] * Y[0] + par["c_Te1"]) * Y[0] + par["c_Te0"]
    dh = (par["c_dh2"] * Y[0] + par["c_dh1"]) * Y[0] + par["c_dh0"]
    k_over_dh = par["k_wr"] / dh
    if u0 == 0:
        dT0 = Y[2] - Te
        min_dT = arb_min_lb(min_dT, dT0)
        D_acc[0] = D_acc[0] + k_over_dh * dT0 * dt_a
    else:
        Ton_acc[0] = Ton_acc[0] + dt_a
    if u1 == 0:
        dT1 = Y[6] - Te
        min_dT = arb_min_lb(min_dT, dT1)
        D_acc[1] = D_acc[1] + k_over_dh * dT1 * dt_a
    else:
        Ton_acc[1] = Ton_acc[1] + dt_a
    return min_dT


def compute_periodic_mass_arb(D_acc, Ton_acc, swap_end, par):
    require(arb_gt(par["M_ref_max"], arb(0)), "M_ref_max must be strictly positive")
    if swap_end:
        Df = D_acc[0] + D_acc[1]
        Tf = Ton_acc[0] + Ton_acc[1]
        eTon = (-Tf * par["inv_tau"]).exp()
        mr = par["M_ref_max"] * (arb(1) - eTon) / (Df.exp() - eTon)
        require(arb_gt(mr, arb(0)), "Periodic mass enclosure not strictly positive")
        return [Df, Df], [mr, mr]
    mrs = []
    for i in range(2):
        eTon = (-Ton_acc[i] * par["inv_tau"]).exp()
        mr = par["M_ref_max"] * (arb(1) - eTon) / (D_acc[i].exp() - eTon)
        require(arb_gt(mr, arb(0)), f"Periodic mass enclosure case {i+1} not strictly positive")
        mrs.append(mr)
    return D_acc, mrs


def integrate_arc_arb(st, u0, u1, comp_q, target, law_cfg_q, h_step, par):
    law_type, P_low_q, P_mid_q, P_high_q = law_cfg_q
    t_name, t_idx, t_thr_q, t_dir = target
    t_thr = frac_to_arb(t_thr_q)
    comp_a = frac_to_arb(comp_q)
    all_gs_q = active_guards_exact(u0, u1, comp_q, law_type, P_low_q, P_mid_q, P_high_q, sym_mode=False)
    require(
        any(idx == t_idx and d == t_dir and thr_q == t_thr_q for (_, idx, thr_q, d) in all_gs_q),
        f"Target {t_name} (idx={t_idx}, dir={t_dir}, thr={t_thr_q}) not active",
    )
    all_gs = [(nm, idx, frac_to_arb(thr_q), d) for (nm, idx, thr_q, d) in all_gs_q]

    h_arb = arb(h_step)
    t_acc = arb(0)
    E_acc = arb(0)
    b0 = st.box()
    P_min = b0[0].lower()
    P_max = b0[0].upper()
    min_margin = check_other_guards_arb(b0, all_gs, t_idx, t_dir)
    min_dT = arb(10**9)
    D_acc = [arb(0), arb(0)]
    Ton_acc = [arb(0), arb(0)]
    require(strictly_before_arb(b0[t_idx], t_thr, t_dir), f"Box not strictly before {t_name} at arc start")

    while arb_lt(t_acc, arb(700)):
        st_n = st.copy()
        Y_tube = arb_lohner_step(st_n, u0, u1, comp_a, h_arb, par)
        if strictly_before_arb(Y_tube[t_idx], t_thr, t_dir):
            min_margin = arb_min_lb(min_margin, check_other_guards_arb(Y_tube, all_gs, t_idx, t_dir))
            P_min = arb_min_lb(P_min, Y_tube[0])
            P_max = arb_max_ub(P_max, Y_tube[0])
            E_acc = E_acc + arb_power_W(Y_tube[0], comp_a, par) * h_arb
            min_dT = accum_closed_mass_arb(Y_tube, u0, u1, h_arb, par, min_dT, D_acc, Ton_acc)
            st = st_n
            t_acc = t_acc + h_arb
            continue
        for hf in (1.0 / 32.0, 1.0 / 256.0, 1.0 / 2048.0, 1.0 / 16384.0):
            if hf >= h_step:
                continue
            hf_a = arb(hf)
            while True:
                st_t = st.copy()
                Y_sub = arb_lohner_step(st_t, u0, u1, comp_a, hf_a, par)
                if strictly_before_arb(Y_sub[t_idx], t_thr, t_dir):
                    min_margin = arb_min_lb(min_margin, check_other_guards_arb(Y_sub, all_gs, t_idx, t_dir))
                    P_min = arb_min_lb(P_min, Y_sub[0])
                    P_max = arb_max_ub(P_max, Y_sub[0])
                    E_acc = E_acc + arb_power_W(Y_sub[0], comp_a, par) * hf_a
                    min_dT = accum_closed_mass_arb(Y_sub, u0, u1, hf_a, par, min_dT, D_acc, Ton_acc)
                    st = st_t
                    t_acc = t_acc + hf_a
                else:
                    break
        require(strictly_before_arb(st.box()[t_idx], t_thr, t_dir), f"Box touched {t_name} before bracket")
        dt_br = 1.0 / 16384.0
        crossed = False
        Y_cross = None
        for _ in range(300):
            st_e = st.copy()
            Y_cross = arb_lohner_step(st_e, u0, u1, comp_a, arb(dt_br), par)
            if strictly_past_arb(st_e.box()[t_idx], t_thr, t_dir):
                crossed = True
                break
            dt_br *= 1.5
        require(crossed and Y_cross is not None, f"Failed to bracket {t_name}")
        min_margin = arb_min_lb(min_margin, check_other_guards_arb(Y_cross, all_gs, t_idx, t_dir))
        P_min = arb_min_lb(P_min, Y_cross[0])
        P_max = arb_max_ub(P_max, Y_cross[0])

        f_minus, _ = arb_eval_f_J(Y_cross, u0, u1, comp_a, par)
        slope = f_minus[t_idx]
        trans_ok = arb_gt(slope, arb(0)) if t_dir > 0 else arb_lt(slope, arb(0))
        require(trans_ok, f"Grazing / wrong sign at {t_name}")

        Yc_br = arb_rough_enclosure(st.xc, u0, u1, comp_a, arb(dt_br), par)
        jc = arb_taylor_ode(st.xc, u0, u1, comp_a, 5, par)
        jyc = arb_taylor_ode(Yc_br, u0, u1, comp_a, 6, par)
        dt_c = arb(0).union(arb(dt_br))
        for _ in range(14):
            dm = arb(dt_c.mid())
            xm = arb_eval_jet(jc, 5, dm, jyc)
            dt_new = dm - (xm[t_idx] - t_thr) / slope
            dt_c = dt_c.intersection(dt_new)
        xc_hit = arb_eval_jet(jc, 5, dt_c, jyc)

        dt_box = arb(0).union(arb(dt_br))
        E_acc = E_acc + arb_power_W(Y_cross[0], comp_a, par) * dt_box
        min_dT = accum_closed_mass_arb(Y_cross, u0, u1, dt_box, par, min_dT, D_acc, Ton_acc)
        E_cross = arb_step_var_taylor5(st.box(), Y_cross, u0, u1, comp_a, dt_box, arb(dt_br), par)
        P_proj = arb_mat(9, 9)
        for i in range(9):
            for j in range(9):
                val = arb(1) if i == j else arb(0)
                if j == t_idx:
                    val = val - f_minus[i] / slope
                P_proj[i, j] = val
        for j in range(9):
            P_proj[t_idx, j] = arb(0)

        DH_step = P_proj * E_cross
        st.M = DH_step * st.M
        rem_new = [arb(0)] * 9
        for i in range(9):
            s_i = arb(0)
            for j in range(9):
                s_i = s_i + DH_step[i, j] * st.rem[j]
            m = arb(xc_hit[i].mid())
            st.xc[i] = m
            rem_new[i] = s_i + (xc_hit[i] - m)
        tm = arb(t_thr.mid())
        st.xc[t_idx] = tm
        rem_new[t_idx] = t_thr - tm
        st.rem = rem_new
        return st, t_acc + dt_box, P_min, P_max, E_acc, min_margin, min_dT, D_acc, Ton_acc
    raise VerificationError(f"Arb tmax exceeded before {t_name}")


SEC8 = [0, 1, 2, 4, 5, 6, 7, 8]
SWAP8 = [0, 5, 6, 8, 1, 2, 3, 4]
S9_MAP = [0, 5, 6, 7, 8, 1, 2, 3, 4]


def verify_orbit_arb(tid, title, x8_center, rad_vec_f, arcs, law_cfg_q, h_step, swap_end, period_mult, spec_mode, polish_iters=0, par=None):
    flint_ctx.prec = 128
    if par is None:
        par = make_params()
    require(isinstance(x8_center, (list, tuple)) and len(x8_center) == 8, f"{tid}: center must be length-8 list")
    require(isinstance(rad_vec_f, (list, tuple)) and len(rad_vec_f) == 8, f"{tid}: rad must be length-8 list")
    x8_center = [parse_strict_number(v, f"{tid}.center[{i}]") for i, v in enumerate(x8_center)]
    rad_vec_f = [parse_strict_number(v, f"{tid}.rad[{i}]", require_positive=True) for i, v in enumerate(rad_vec_f)]
    expected_pm = 2 if swap_end else 1
    require(
        period_mult == expected_pm,
        f"{tid}: period_mult={period_mult} inconsistent with swap_at_end={swap_end} (expected {expected_pm})",
    )
    validate_itinerary_8d_arb(arcs, law_cfg_q, swap_end)
    t0 = time.time()

    def eval_box(rvec):
        xc = [arb(0)] * 9
        r0 = [arb(0)] * 9
        xc[3] = arb(5)
        for k in range(8):
            xc[SEC8[k]] = arb(x8_center[k])
            r0[SEC8[k]] = arb(0, rvec[k])
        st = ArbLohner(xc, r0)
        T_box = arb(0)
        E_tot = arb(0)
        P_min = arb(10**9)
        P_max = arb(-10**9)
        mm = arb(10**9)
        min_dT = arb(10**9)
        D_tot = [arb(0), arb(0)]
        Ton_tot = [arb(0), arb(0)]
        for arc in arcs:
            u0, u1, c_q = arc[0], arc[1], arc[2]
            target = arc[6]
            st, dt, pmn, pmx, Ea, mg, dT_a, D_a, Ton_a = integrate_arc_arb(st, u0, u1, c_q, target, law_cfg_q, h_step, par)
            T_box = T_box + dt
            E_tot = E_tot + Ea
            P_min = arb_min_lb(P_min, pmn)
            P_max = arb_max_ub(P_max, pmx)
            mm = arb_min_lb(mm, mg)
            min_dT = arb_min_lb(min_dT, dT_a)
            D_tot[0] = D_tot[0] + D_a[0]
            D_tot[1] = D_tot[1] + D_a[1]
            Ton_tot[0] = Ton_tot[0] + Ton_a[0]
            Ton_tot[1] = Ton_tot[1] + Ton_a[1]
        b = st.box()
        idx_map = SWAP8 if swap_end else SEC8
        fx = [b[idx_map[i]] for i in range(8)]
        J = arb_mat(8, 8)
        for i in range(8):
            for j in range(8):
                J[i, j] = st.M[idx_map[i], SEC8[j]]
        D_out, mr_out = compute_periodic_mass_arb(D_tot, Ton_tot, swap_end, par)
        require(arb_gt(min_dT, arb(0)), f"{tid}: closed-valve min(Tw - Te) not strictly positive")
        return fx, J, T_box, E_tot / T_box, P_min, P_max, mm, min_dT, D_out, mr_out

    x8_center = list(x8_center)
    for _ in range(polish_iters):
        fx_t, J_t, _, _, _, _, _, _, _, _ = eval_box([0.0] * 8)
        Fm = np.array([x8_center[i] - float(fx_t[i].mid()) for i in range(8)])
        if np.max(np.abs(Fm)) < 1e-12:
            break
        DFm = np.eye(8) - np.array([[float(J_t[i, j].mid()) for j in range(8)] for i in range(8)])
        dx = np.linalg.solve(DFm, Fm)
        for i in range(8):
            x8_center[i] -= float(dx[i])
            if i in (3, 7):
                x8_center[i] = max(0.0, x8_center[i])

    fx_pt, _, _, _, _, _, _, _, _, _ = eval_box([0.0] * 8)
    _, J_bx, T_bx, W_bx, P_min, P_max, mm, min_dT, D_out, mr_out = eval_box(rad_vec_f)

    I8 = arb_mat(8, 8)
    for i in range(8):
        I8[i, i] = arb(1)
    DF = np.array([[float((I8[i, j] - J_bx[i, j]).mid()) for j in range(8)] for i in range(8)])
    A_np = np.linalg.inv(DF)
    A = arb_mat(8, 8)
    for i in range(8):
        for j in range(8):
            A[i, j] = arb(float(A_np[i, j]))
    Mk = I8 - A * (I8 - J_bx)
    norm_Mk_arb = arb(0)
    for i in range(8):
        rs = sum((abs(Mk[i, j]) * arb(rad_vec_f[j]) / arb(rad_vec_f[i]) for j in range(8)), arb(0))
        norm_Mk_arb = arb_max_ub(norm_Mk_arb, rs)
    norm_Mk = arb_hi_f(norm_Mk_arb)
    rad_vec = [arb(0, rad_vec_f[i]) for i in range(8)]
    res_vec = [arb(x8_center[i]) - fx_pt[i] for i in range(8)]
    kok = arb_lt(norm_Mk_arb, arb(1))
    for i in range(8):
        t1 = sum((-A[i, k] * res_vec[k] for k in range(8)), arb(0))
        t2 = sum((Mk[i, k] * rad_vec[k] for k in range(8)), arb(0))
        K_off = t1 + t2
        if not (arb_gt(K_off, -arb(rad_vec_f[i])) and arb_lt(K_off, arb(rad_vec_f[i]))):
            kok = False

    M_arb = (J_bx * J_bx) if swap_end else J_bx
    M_mid = np.array([[float(M_arb[i, j].mid()) for j in range(8)] for i in range(8)])
    M_rad = np.array([[float(M_arb[i, j].rad()) for j in range(8)] for i in range(8)])
    ve, V_e = np.linalg.eig(M_mid)
    ord_e = np.argsort(np.abs(ve))[::-1]
    lead = [k for k in ord_e if abs(ve[k]) > 1e-3]
    Al = np.column_stack([V_e[:, k] / np.linalg.norm(V_e[:, k]) for k in lead])
    U, _, _ = np.linalg.svd(Al)
    V0 = np.column_stack([Al, U[:, len(lead) :]])
    if spec_mode == "pf":
        R0 = np.linalg.inv(V0)
        D0 = R0 @ M_mid @ V0
        E0 = np.abs(R0) @ M_rad @ np.abs(V0)
        pv, pvec = np.linalg.eig(np.abs(D0) + E0)
        w = np.maximum(np.abs(pvec[:, np.argmax(pv.real)].real), 1e-6)
        V = V0 @ np.diag(w)
    else:
        V = V0 @ np.diag([1.0] * len(lead) + [0.01] * (8 - len(lead)))
    V_acb = acb_mat(8, 8)
    M_acb = acb_mat(8, 8)
    for i in range(8):
        for j in range(8):
            V_acb[i, j] = acb(arb(float(V[i, j].real)), arb(float(V[i, j].imag)))
            M_acb[i, j] = acb(M_arb[i, j], arb(0))
    D_acb = V_acb.inv() * M_acb * V_acb
    disks = []
    for i in range(8):
        dii = D_acb[i, i]
        ctr = acb(arb(dii.real.mid()), arb(dii.imag.mid()))
        r = abs(dii - ctr)
        rad_a = arb(r.mid()) + arb(r.rad())
        for j in range(8):
            if j != i:
                z = abs(D_acb[i, j])
                rad_a = rad_a + arb(z.mid()) + arb(z.rad())
        ca = abs(ctr)
        lo_a = (ca - rad_a).lower()
        lo_pos = lo_a if lo_a > arb(0) else arb(0)
        hi_a = (ca + rad_a).upper()
        disks.append((float(ca.mid()), lo_pos, hi_a))
    disks.sort(key=lambda t: t[0], reverse=True)
    if spec_mode == "pf":
        rho_a = arb(0)
        for d in disks:
            rho_a = arb_max_ub(rho_a, d[2])
        spec_ok = arb_lt(rho_a, arb(1))
        rho_ub = arb_hi_f(rho_a)
        spec_info = {"rho_ub": rho_ub}
        spec_str = f"rho <= {fmt_ceil(rho_ub, 7)} {'< 1' if rho_ub < 1.0 else '>= 1'}"
    else:
        lam1_lo_a, lam1_hi_a = disks[0][1], disks[0][2]
        rest_a = arb(0)
        for d in disks[1:]:
            rest_a = arb_max_ub(rest_a, d[2])
        spec_ok = arb_gt(lam1_lo_a, arb(1)) and arb_lt(rest_a, arb(1))
        lam1_lo, lam1_hi, rest_ub = arb_lo_f(lam1_lo_a), arb_hi_f(lam1_hi_a), arb_hi_f(rest_a)
        spec_info = {"lam1_lo": lam1_lo, "lam1_hi": lam1_hi, "rest_ub": rest_ub}
        spec_str = (
            f"lam_1 in [{fmt_floor(lam1_lo, 7)}, {fmt_ceil(lam1_hi, 7)}] {'> 1' if lam1_lo > 1.0 else '<= 1'}, "
            f"max|lam_{{2..8}}| <= {fmt_ceil(rest_ub, 7)} {'< 1' if rest_ub < 1.0 else '>= 1'}"
        )

    Tfull = arb(period_mult) * T_bx
    P_min_f, P_max_f = arb_lo_f(P_min), arb_hi_f(P_max)
    mm_f = arb_lo_f(mm)
    min_dT_f = arb_lo_f(min_dT)
    dt_s = time.time() - t0
    print("\n================================================================================")
    print(f"INDEPENDENT ARB REPLICATION ({dt_s:.1f}s): {title}")
    print("================================================================================")
    lbl_p = "Doubled Half-Return Enclosure 2*tau(B)" if swap_end else "Whole-Box Period"
    print(f"  {lbl_p} T* in [{fmt_floor(arb_lo_f(Tfull), 8)}, {fmt_ceil(arb_hi_f(Tfull), 8)}] s")
    print(f"  Global Rigorous P(t) in [{fmt_floor(P_min_f, 8)}, {fmt_ceil(P_max_f, 8)}] bar | min_other_guard >= {fmt_floor_sci(mm_f, 4)}")
    print(f"  Rigorous Power W_bar in [{fmt_floor(arb_lo_f(W_bx), 4)}, {fmt_ceil(arb_hi_f(W_bx), 4)}] W")
    print(
        f"  Closed-valve min(Tw-Te) >= {fmt_floor(min_dT_f, 6)} K | D0=[{fmt_floor(arb_lo_f(D_out[0]), 4)},{fmt_ceil(arb_hi_f(D_out[0]), 4)}], "
        f"D1=[{fmt_floor(arb_lo_f(D_out[1]), 4)},{fmt_ceil(arb_hi_f(D_out[1]), 4)}] | mr0*=[{fmt_floor_sci(arb_lo_f(mr_out[0]), 4)},{fmt_ceil_sci(arb_hi_f(mr_out[0]), 4)}]"
    )
    print(f"  Krawczyk ||I - A(I-J)||_w <= {fmt_ceil(norm_Mk, 6)} -> {'PASS' if kok else 'FAIL'}")
    print(f"  Arb Gershgorin: {spec_str} -> {'PASS' if spec_ok else 'FAIL'}")
    require(kok and spec_ok, f"Independent Arb replication failed for {tid}")
    J_pairs = [[arb_lo_f(J_bx[i, j]), arb_hi_f(J_bx[i, j])] for i in range(8) for j in range(8)]
    return {
        "T_lo": arb_lo_f(Tfull),
        "T_hi": arb_hi_f(Tfull),
        "P_min": P_min_f,
        "P_max": P_max_f,
        "W_lo": arb_lo_f(W_bx),
        "W_hi": arb_hi_f(W_bx),
        "min_other_margin": mm_f,
        "min_Tw_Te_closed_lo": min_dT_f,
        "D_closed": [[arb_lo_f(D_out[0]), arb_hi_f(D_out[0])], [arb_lo_f(D_out[1]), arb_hi_f(D_out[1])]],
        "mr_star": [[arb_lo_f(mr_out[0]), arb_hi_f(mr_out[0])], [arb_lo_f(mr_out[1]), arb_hi_f(mr_out[1])]],
        "krawczyk_norm": norm_Mk,
        "spectrum": spec_info,
        "J_box": J_pairs,
        "_J_arb": J_bx,
        "pass": True,
    }


SEC4 = [0, 1, 2, 4]


def verify_sync_bouligand_arb(tid, title, y4_init, rad4_f, arcs, law_cfg_q, c_init_q, h_step=0.25, polish_iters=0, par=None):
    """Independent 128-bit Arb validated-ODE replication of a 4D synchronous orbit + 8x8 Bouligand Jacobian."""
    flint_ctx.prec = 128
    if par is None:
        par = make_params()
    require(isinstance(y4_init, (list, tuple)) and len(y4_init) == 4, f"{tid}: center must be length-4 list")
    require(isinstance(rad4_f, (list, tuple)) and len(rad4_f) == 4, f"{tid}: rad must be length-4 list")
    y4_init = [parse_strict_number(v, f"{tid}.center[{i}]") for i, v in enumerate(y4_init)]
    rad4_f = [parse_strict_number(v, f"{tid}.rad[{i}]", require_positive=True) for i, v in enumerate(rad4_f)]
    validate_itinerary_sync_arb(arcs, law_cfg_q, c_init_q)
    t0 = time.time()
    law_type, P_low_q, P_mid_q, P_high_q = law_cfg_q
    c_init_a = frac_to_arb(c_init_q)

    def step_both(s, mb, u0, u1, c_a, h_a):
        Yc = arb_rough_enclosure(s.xc, u0, u1, c_a, h_a, par)
        jc = arb_taylor_ode(s.xc, u0, u1, c_a, 5, par)
        jyc = arb_taylor_ode(Yc, u0, u1, c_a, 6, par)
        xc_n = arb_eval_jet(jc, 5, h_a, jyc)
        xb = s.box()
        Yt = arb_rough_enclosure(xb, u0, u1, c_a, h_a, par)
        E = arb_step_var_taylor5(xb, Yt, u0, u1, c_a, h_a, h_a, par)
        s.M = E * s.M
        mb = E * mb
        rn = [arb(0)] * 9
        for i in range(9):
            ss = sum((E[i, j] * s.rem[j] for j in range(9)), arb(0))
            m = arb(xc_n[i].mid())
            s.xc[i] = m
            rn[i] = ss + (xc_n[i] - m)
        s.rem = rn
        return mb, Yt

    def eval_sync(r4):
        xc = [arb(y4_center[0]), arb(y4_center[1]), arb(y4_center[2]), arb(5), arb(y4_center[3]),
              arb(y4_center[1]), arb(y4_center[2]), arb(5), arb(y4_center[3])]
        r0 = [arb(0, r4[0]), arb(0, r4[1]), arb(0, r4[2]), arb(0), arb(0, r4[3]), arb(0), arb(0), arb(0), arb(0)]
        st = ArbLohner(xc, r0)
        st.M[5, 1] = arb(1)
        st.M[6, 2] = arb(1)
        st.M[8, 4] = arb(1)
        b0 = st.box()
        f10_0, _ = arb_eval_f_J(b0, 1, 0, c_init_a, par)
        require(arb_gt(f10_0[7], arb(0)), f"{tid}: initial Bouligand gap slope f10[7] not > 0")
        M_bou = build_proj(f10_0, 7)
        M_pre_uoff = None
        T_box = arb(0)
        E_tot = arb(0)
        P_min = b0[0].lower()
        P_max = b0[0].upper()
        mm = arb(10**9)
        min_dT = arb(10**9)
        D_tot = [arb(0), arb(0)]
        Ton_tot = [arb(0), arb(0)]

        for arc in arcs:
            u0, u1, c_q = arc[0], arc[1], arc[2]
            c_a = frac_to_arb(c_q)
            t_name, gidx, gthr_q, gdir = arc[6]
            gthr = frac_to_arb(gthr_q)
            is_uoff = arc[7]
            all_gs = active_guards_arb(u0, u1, c_q, law_type, P_low_q, P_mid_q, P_high_q, sym_mode=True)
            mm = arb_min_lb(mm, check_other_guards_arb(st.box(), all_gs, gidx, gdir))
            require(strictly_before_arb(st.box()[gidx], gthr, gdir), f"{tid}: box not strictly before {t_name} at sync arc start")
            h_a = arb(h_step)
            t_acc = arb(0)
            arc_done = False
            while arb_lt(t_acc, arb(700)):
                st_n = st.copy()
                mb_n, Yt = step_both(st_n, M_bou, u0, u1, c_a, h_a)
                if strictly_before_arb(Yt[gidx], gthr, gdir):
                    mm = arb_min_lb(mm, check_other_guards_arb(Yt, all_gs, gidx, gdir))
                    P_min = arb_min_lb(P_min, Yt[0])
                    P_max = arb_max_ub(P_max, Yt[0])
                    E_tot = E_tot + arb_power_W(Yt[0], c_a, par) * h_a
                    min_dT = accum_closed_mass_arb(Yt, u0, u1, h_a, par, min_dT, D_tot, Ton_tot)
                    st, M_bou = st_n, mb_n
                    t_acc = t_acc + h_a
                    continue
                for hf in (1.0 / 32.0, 1.0 / 256.0, 1.0 / 2048.0, 1.0 / 16384.0):
                    if hf >= h_step:
                        continue
                    hf_a = arb(hf)
                    while True:
                        st_t = st.copy()
                        mb_t, Ys = step_both(st_t, M_bou, u0, u1, c_a, hf_a)
                        if strictly_before_arb(Ys[gidx], gthr, gdir):
                            mm = arb_min_lb(mm, check_other_guards_arb(Ys, all_gs, gidx, gdir))
                            P_min = arb_min_lb(P_min, Ys[0])
                            P_max = arb_max_ub(P_max, Ys[0])
                            E_tot = E_tot + arb_power_W(Ys[0], c_a, par) * hf_a
                            min_dT = accum_closed_mass_arb(Ys, u0, u1, hf_a, par, min_dT, D_tot, Ton_tot)
                            st, M_bou = st_t, mb_t
                            t_acc = t_acc + hf_a
                        else:
                            break
                require(strictly_before_arb(st.box()[gidx], gthr, gdir), f"{tid}: box touched {t_name} before crossing bracket")
                dt_br = 1.0 / 16384.0
                crossed = False
                Yc = None
                for _ in range(300):
                    st_e = st.copy()
                    _, Yc = step_both(st_e, M_bou, u0, u1, c_a, arb(dt_br))
                    if strictly_past_arb(st_e.box()[gidx], gthr, gdir):
                        crossed = True
                        break
                    dt_br *= 1.5
                require(crossed and Yc is not None, f"{tid}: failed to bracket {t_name}")
                mm = arb_min_lb(mm, check_other_guards_arb(Yc, all_gs, gidx, gdir))
                P_min = arb_min_lb(P_min, Yc[0])
                P_max = arb_max_ub(P_max, Yc[0])
                fm, _ = arb_eval_f_J(Yc, u0, u1, c_a, par)
                slope = fm[gidx]
                trans_ok = arb_gt(slope, arb(0)) if gdir > 0 else arb_lt(slope, arb(0))
                require(trans_ok, f"{tid}: grazing at {t_name}")

                Yc_br = arb_rough_enclosure(st.xc, u0, u1, c_a, arb(dt_br), par)
                jc = arb_taylor_ode(st.xc, u0, u1, c_a, 5, par)
                jyc = arb_taylor_ode(Yc_br, u0, u1, c_a, 6, par)
                dt_c = arb(0).union(arb(dt_br))
                for _ in range(14):
                    dm = arb(dt_c.mid())
                    xm = arb_eval_jet(jc, 5, dm, jyc)
                    dt_c = dt_c.intersection(dm - (xm[gidx] - gthr) / slope)
                xc_hit = arb_eval_jet(jc, 5, dt_c, jyc)
                dt_box = arb(0).union(arb(dt_br))
                E_tot = E_tot + arb_power_W(Yc[0], c_a, par) * dt_box
                min_dT = accum_closed_mass_arb(Yc, u0, u1, dt_box, par, min_dT, D_tot, Ton_tot)
                E_cross = arb_step_var_taylor5(st.box(), Yc, u0, u1, c_a, dt_box, arb(dt_br), par)

                P_g = build_proj(fm, gidx)
                DH = P_g * E_cross
                st.M = DH * st.M
                M_bou = DH * M_bou
                rn = [arb(0)] * 9
                for i in range(9):
                    ss = sum((DH[i, j] * st.rem[j] for j in range(9)), arb(0))
                    m = arb(xc_hit[i].mid())
                    st.xc[i] = m
                    rn[i] = ss + (xc_hit[i] - m)
                tm = arb(gthr.mid())
                st.xc[gidx] = tm
                rn[gidx] = gthr - tm
                st.rem = rn
                if is_uoff:
                    M_pre_uoff = arb_mat(8, 8)
                    for i in range(8):
                        for j in range(8):
                            M_pre_uoff[i, j] = M_bou[SEC8[i], SEC8[j]]
                    bh = st.box()
                    f01, _ = arb_eval_f_J(bh, 0, 1, c_a, par)
                    require(arb_lt(f01[7], arb(0)), f"{tid}: u_off gap slope not < 0")
                    M_bou = build_proj(f01, 7) * M_bou
                T_box = T_box + t_acc + dt_box
                arc_done = True
                break
            require(arc_done, f"{tid}: sync arc {t_name} exceeded 700s time limit without crossing")
        b = st.box()
        fy4 = [b[SEC4[i]] for i in range(4)]
        J4 = arb_mat(4, 4)
        for i in range(4):
            for j in range(4):
                J4[i, j] = st.M[SEC4[i], SEC4[j]]
        Jbou = arb_mat(8, 8)
        for i in range(8):
            for j in range(8):
                Jbou[i, j] = M_bou[SEC8[i], SEC8[j]]
        require(M_pre_uoff is not None, f"{tid}: M_pre_uoff was not captured")
        D_out, mr_out = compute_periodic_mass_arb(D_tot, Ton_tot, False, par)
        require(arb_gt(min_dT, arb(0)), f"{tid}: closed-valve min(Tw - Te) not strictly positive")
        return fy4, J4, Jbou, M_pre_uoff, T_box, E_tot / T_box, P_min, P_max, mm, min_dT, D_out, mr_out

    y4_center = list(y4_init)
    for _ in range(polish_iters):
        fy_t, J4_t, _, _, _, _, _, _, _, _, _, _ = eval_sync([0.0] * 4)
        Fm = np.array([y4_center[i] - float(fy_t[i].mid()) for i in range(4)])
        if np.max(np.abs(Fm)) < 1e-12:
            break
        DFm = np.eye(4) - np.array([[float(J4_t[i, j].mid()) for j in range(4)] for i in range(4)])
        dy = np.linalg.solve(DFm, Fm)
        for i in range(4):
            y4_center[i] -= float(dy[i])
            if i == 3:
                y4_center[i] = max(0.0, y4_center[i])

    fy_pt, _, _, _, _, _, _, _, _, _, _, _ = eval_sync([0.0] * 4)
    _, J4_bx, Jb_bx, Jpre_bx, T_bx, W_bx, P_min, P_max, mm, min_dT, D_out, mr_out = eval_sync(rad4_f)

    I4 = arb_mat(4, 4)
    for i in range(4):
        I4[i, i] = arb(1)
    DF4 = np.array([[float((I4[i, j] - J4_bx[i, j]).mid()) for j in range(4)] for i in range(4)])
    A4_np = np.linalg.inv(DF4)
    A4 = arb_mat(4, 4)
    for i in range(4):
        for j in range(4):
            A4[i, j] = arb(float(A4_np[i, j]))
    Mk = I4 - A4 * (I4 - J4_bx)
    norm_Mk_arb = arb(0)
    for i in range(4):
        rs = sum((abs(Mk[i, j]) * arb(rad4_f[j]) / arb(rad4_f[i]) for j in range(4)), arb(0))
        norm_Mk_arb = arb_max_ub(norm_Mk_arb, rs)
    norm_Mk = arb_hi_f(norm_Mk_arb)
    rad4_a = [arb(0, rad4_f[i]) for i in range(4)]
    res4 = [arb(y4_center[i]) - fy_pt[i] for i in range(4)]
    kok = arb_lt(norm_Mk_arb, arb(1))
    for i in range(4):
        t1 = sum((-A4[i, k] * res4[k] for k in range(4)), arb(0))
        t2 = sum((Mk[i, k] * rad4_a[k] for k in range(4)), arb(0))
        K_off = t1 + t2
        if not (arb_gt(K_off, -arb(rad4_f[i])) and arb_lt(K_off, arb(rad4_f[i]))):
            kok = False

    P_min_f, P_max_f = arb_lo_f(P_min), arb_hi_f(P_max)
    mm_f = arb_lo_f(mm)
    min_dT_f = arb_lo_f(min_dT)
    dt_s = time.time() - t0
    print("\n================================================================================")
    print(f"INDEPENDENT ARB SYNC REPLICATION ({dt_s:.1f}s): {title}")
    print("================================================================================")
    print(f"  Whole-Box Period T_sync* in [{fmt_floor(arb_lo_f(T_bx), 8)}, {fmt_ceil(arb_hi_f(T_bx), 8)}] s")
    print(f"  Global Rigorous P(t) in [{fmt_floor(P_min_f, 8)}, {fmt_ceil(P_max_f, 8)}] bar | min_other_guard >= {fmt_floor_sci(mm_f, 4)}")
    print(f"  Rigorous Power W_bar in [{fmt_floor(arb_lo_f(W_bx), 4)}, {fmt_ceil(arb_hi_f(W_bx), 4)}] W")
    print(
        f"  Closed-valve min(Tw-Te) >= {fmt_floor(min_dT_f, 6)} K | D=[{fmt_floor(arb_lo_f(D_out[0]), 4)},{fmt_ceil(arb_hi_f(D_out[0]), 4)}] "
        f"| mr*=[{fmt_floor_sci(arb_lo_f(mr_out[0]), 4)},{fmt_ceil_sci(arb_hi_f(mr_out[0]), 4)}]"
    )
    print(f"  4D Sync Krawczyk ||I - A(I-J4)||_w <= {fmt_ceil(norm_Mk, 6)} -> {'PASS' if kok else 'FAIL'}")
    require(kok, f"Independent Arb sync Krawczyk failed for {tid}")
    J_pairs = [[arb_lo_f(Jb_bx[i, j]), arb_hi_f(Jb_bx[i, j])] for i in range(8) for j in range(8)]
    Jpre_pairs = [[arb_lo_f(Jpre_bx[i, j]), arb_hi_f(Jpre_bx[i, j])] for i in range(8) for j in range(8)]
    return {
        "T_lo": arb_lo_f(T_bx),
        "T_hi": arb_hi_f(T_bx),
        "P_min": P_min_f,
        "P_max": P_max_f,
        "W_lo": arb_lo_f(W_bx),
        "W_hi": arb_hi_f(W_bx),
        "min_other_margin": mm_f,
        "min_Tw_Te_closed_lo": min_dT_f,
        "D_closed": [[arb_lo_f(D_out[0]), arb_hi_f(D_out[0])], [arb_lo_f(D_out[1]), arb_hi_f(D_out[1])]],
        "mr_star": [[arb_lo_f(mr_out[0]), arb_hi_f(mr_out[0])], [arb_lo_f(mr_out[1]), arb_hi_f(mr_out[1])]],
        "krawczyk_norm": norm_Mk,
        "J_box": J_pairs,
        "J_pre_uoff": Jpre_pairs,
        "_J_arb": Jb_bx,
        "_Jpre_arb": Jpre_bx,
        "pass": True,
    }


# ---------------------------------------------------------------------------
# PART B: Dual-backend (mpmath.iv 50d + Arb 160b) Spectral Certification
# ---------------------------------------------------------------------------
def m_iv(lo, hi=None):
    return mp.iv.mpf(lo) if hi is None else mp.iv.mpf([lo, hi])


def m_cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def m_csub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def m_cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def m_cabs_iv(a):
    return mp.iv.sqrt(a[0] ** 2 + a[1] ** 2)


def m_cabs_ub(a):
    return mp.iv.mpf(m_cabs_iv(a).b)


def m_cmat_mul(A, B):
    n = len(A)
    z = (m_iv(0), m_iv(0))
    C = [[z] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = z
            for k in range(n):
                s = m_cadd(s, m_cmul(A[i][k], B[k][j]))
            C[i][j] = s
    return C


def arb_cabs_ub(z):
    r = abs(z)
    return arb(r.mid()) + arb(r.rad())


def load_J_both(path):
    _sync_mp_prec()
    p_obj = pathlib.Path(path)
    require(p_obj.exists(), f"Missing Jacobian file: {p_obj}")
    vals = np.loadtxt(p_obj)
    require(vals.shape == (64, 2), f"Expected (64, 2) interval Jacobian file at {p_obj}, got {vals.shape}")
    J_mid = np.zeros((8, 8))
    J_mp = [[None] * 8 for _ in range(8)]
    J_arb = arb_mat(8, 8)
    for i in range(8):
        for j in range(8):
            lo, hi = validate_finite_interval(float(vals[i * 8 + j, 0]), float(vals[i * 8 + j, 1]), f"{p_obj.name}({i},{j})")
            J_mid[i, j] = 0.5 * (lo + hi)
            J_mp[i][j] = m_iv(lo, hi)
            J_arb[i, j] = arb(lo).union(arb(hi))
    return J_mid, J_mp, J_arb


def mp_complex_solve_7x7_rigorous(A7_mp, b7_mp, ctx="A7_mp"):
    """Rigorous 50-digit mpmath.iv Neumann enclosure of A7 * u = b7 over complex interval matrix A7_mp."""
    A7_mid = np.zeros((7, 7), dtype=np.complex128)
    for i in range(7):
        for j in range(7):
            A7_mid[i, j] = complex(float(A7_mp[i][j][0].mid), float(A7_mp[i][j][1].mid))
    try:
        R7_np = np.linalg.inv(A7_mid)
    except np.linalg.LinAlgError as exc:
        raise VerificationError(f"{ctx}: midpoint eigenvector system singular") from exc
    R7_mp = [[(m_iv(float(R7_np[i, j].real)), m_iv(float(R7_np[i, j].imag))) for j in range(7)] for i in range(7)]
    RA_mp = m_cmat_mul(R7_mp, A7_mp)
    norm_E = m_iv(0)
    for i in range(7):
        rs = m_iv(0)
        for j in range(7):
            id_ij = (m_iv(1), m_iv(0)) if i == j else (m_iv(0), m_iv(0))
            rs = rs + m_cabs_ub(m_csub(id_ij, RA_mp[i][j]))
        if rs.b > norm_E.b:
            norm_E = m_iv(rs.b)
    require(norm_E.b < m_iv("0.9").a, f"{ctx}: interval Neumann contraction failed (||I-R*A||_inf={mp_hi_f(norm_E):.3e})")
    c_vec = []
    norm_c = m_iv(0)
    for i in range(7):
        s_i = (m_iv(0), m_iv(0))
        for j in range(7):
            s_i = m_cadd(s_i, m_cmul(R7_mp[i][j], b7_mp[j]))
        c_vec.append(s_i)
        ci_ub = m_cabs_ub(s_i)
        if ci_ub.b > norm_c.b:
            norm_c = m_iv(ci_ub.b)
    err = (norm_E / (m_iv(1) - norm_E)) * norm_c
    eb = m_iv(-err.b, err.b)
    return [(c_vec[i][0] + eb, c_vec[i][1] + eb) for i in range(7)]


def certify_spectrum_dual(tid, name, path=None, square=False, mode="pf", pre_uoff_path=None, j_arb_override=None, pre_uoff_arb_override=None):
    _sync_mp_prec()
    flint_ctx.prec = 160
    if j_arb_override is not None:
        J_arb = j_arb_override
        J_mid = np.array([[float(J_arb[i, j].mid()) for j in range(8)] for i in range(8)])
        J_mp = [[arb_to_mp_iv(J_arb[i, j]) for j in range(8)] for i in range(8)]
    else:
        require(path is not None, f"{tid}: path required when j_arb_override is None")
        J_mid, J_mp, J_arb = load_J_both(path)
    pre_uoff_arb = pre_uoff_arb_override
    pre_uoff_mp = None
    if pre_uoff_arb is not None:
        pre_uoff_mp = [[arb_to_mp_iv(pre_uoff_arb[i, j]) for j in range(8)] for i in range(8)]
    elif pre_uoff_path is not None:
        _, pre_uoff_mp, pre_uoff_arb = load_J_both(pre_uoff_path)

    if square:
        M_mid = J_mid @ J_mid
        M_mp = [[m_iv(0) for _ in range(8)] for _ in range(8)]
        for i in range(8):
            for j in range(8):
                s_ij = m_iv(0)
                for k in range(8):
                    s_ij = s_ij + J_mp[i][k] * J_mp[k][j]
                M_mp[i][j] = s_ij
        M_arb = J_arb * J_arb
    else:
        M_mid, M_mp, M_arb = J_mid, J_mp, J_arb

    M_rad = np.array([[float(M_mp[i][j].delta) / 2.0 for j in range(8)] for i in range(8)])
    vals_e, vecs_e = np.linalg.eig(M_mid)
    order = np.argsort(np.abs(vals_e))[::-1]
    lead = [k for k in order if abs(vals_e[k]) > 1e-3]
    A_lead = np.column_stack([vecs_e[:, k] / np.linalg.norm(vecs_e[:, k]) for k in lead])
    U_svd, _, _ = np.linalg.svd(A_lead)
    V0 = np.column_stack([A_lead, U_svd[:, len(lead) :]])

    if mode == "pf":
        R0 = np.linalg.inv(V0)
        D0 = R0 @ M_mid @ V0
        E0 = np.abs(R0) @ M_rad @ np.abs(V0)
        pf_vals, pf_vecs = np.linalg.eig(np.abs(D0) + E0)
        pf_idx = int(np.argmax(pf_vals.real))
        w = np.maximum(np.abs(pf_vecs[:, pf_idx].real), 1e-6)
        V = V0 @ np.diag(w)
    else:
        w = np.array([1.0] * len(lead) + [0.01] * (8 - len(lead)))
        V = V0 @ np.diag(w)
    R = np.linalg.inv(V)

    # Backend 1: Pure mpmath.iv (50 decimal digits)
    V_mp = [[(m_iv(float(V[i, j].real)), m_iv(float(V[i, j].imag))) for j in range(8)] for i in range(8)]
    R_mp = [[(m_iv(float(R[i, j].real)), m_iv(float(R[i, j].imag))) for j in range(8)] for i in range(8)]
    RV_mp = m_cmat_mul(R_mp, V_mp)

    norm_E_mp = m_iv(0)
    norm_R_mp = m_iv(0)
    for i in range(8):
        rsE = m_iv(0)
        rsR = m_iv(0)
        for j in range(8):
            id_ij = (m_iv(1), m_iv(0)) if i == j else (m_iv(0), m_iv(0))
            rsE = rsE + m_cabs_ub(m_csub(id_ij, RV_mp[i][j]))
            rsR = rsR + m_cabs_ub(R_mp[i][j])
        if rsE.b > norm_E_mp.b:
            norm_E_mp = m_iv(rsE.b)
        if rsR.b > norm_R_mp.b:
            norm_R_mp = m_iv(rsR.b)
    require(norm_E_mp.b < m_iv("0.01").a, f"R*V inversion inaccurate: {norm_E_mp}")
    err_Vinv_mp = (norm_E_mp / (m_iv(1) - norm_E_mp)) * norm_R_mp
    err_box_mp = m_iv(-err_Vinv_mp.b, err_Vinv_mp.b)
    Vinv_mp = [[m_cadd(R_mp[i][j], (err_box_mp, err_box_mp)) for j in range(8)] for i in range(8)]
    M_cmp = [[(M_mp[i][j], m_iv(0)) for j in range(8)] for i in range(8)]
    D_mp = m_cmat_mul(m_cmat_mul(Vinv_mp, M_cmp), V_mp)

    disks_mp = []
    for i in range(8):
        c_re_iv = m_iv(D_mp[i][i][0].mid)
        c_im_iv = m_iv(D_mp[i][i][1].mid)
        c_rad_iv = m_cabs_ub(m_csub(D_mp[i][i], (c_re_iv, c_im_iv)))
        off_rad_iv = m_iv(0)
        for j in range(8):
            if j != i:
                off_rad_iv = off_rad_iv + m_cabs_ub(D_mp[i][j])
        tot_rad_iv = c_rad_iv + off_rad_iv
        c_abs_iv = m_cabs_iv((c_re_iv, c_im_iv))
        lo_iv = c_abs_iv - tot_rad_iv
        hi_iv = c_abs_iv + tot_rad_iv
        lom = lo_iv.a if lo_iv.a > 0 else m_iv(0).a
        him = hi_iv.b
        disks_mp.append((float(c_abs_iv.mid), c_re_iv, c_im_iv, tot_rad_iv, lom, him, i))
    disks_mp.sort(key=lambda t: t[0], reverse=True)

    # Backend 2: Pure python-flint Arb (160-bit)
    V_acb = acb_mat(8, 8)
    M_acb = acb_mat(8, 8)
    for i in range(8):
        for j in range(8):
            V_acb[i, j] = acb(arb(float(V[i, j].real)), arb(float(V[i, j].imag)))
            M_acb[i, j] = acb(M_arb[i, j], arb(0))
    Vinv_acb = V_acb.inv()
    D_acb = Vinv_acb * M_acb * V_acb

    disks_arb = []
    for i in range(8):
        dii = D_acb[i, i]
        c_re = arb(dii.real.mid())
        c_im = arb(dii.imag.mid())
        c_ctr = acb(c_re, c_im)
        c_rad = arb_cabs_ub(dii - c_ctr)
        off_rad = arb(0)
        for j in range(8):
            if j != i:
                off_rad = off_rad + arb_cabs_ub(D_acb[i, j])
        tot_rad = c_rad + off_rad
        c_abs = abs(c_ctr)
        lo_a = (c_abs - tot_rad).lower()
        hi_a = (c_abs + tot_rad).upper()
        lo_pos = lo_a if lo_a > arb(0) else arb(0)
        disks_arb.append((float(c_abs.mid()), c_re, c_im, tot_rad, lo_pos, hi_a, i))
    disks_arb.sort(key=lambda t: t[0], reverse=True)

    print(f"\n=== DUAL-BACKEND RIGOROUS GERSHGORIN (mpmath.iv 50d + Arb 160b): {name} ===")
    print(f"  mode={mode} | ||I - R*V||_inf(mp) <= {fmt_ceil_sci(mp_hi_f(norm_E_mp), 3)}")
    for k in range(5):
        _, cr_iv, ci_iv, tr_iv, lom, him, _ = disks_mp[k]
        _, _, _, _, lom_a, him_a, _ = disks_arb[k]
        print(
            f"  Disk {k+1}: ctr~={float(cr_iv.mid):+.7f}{float(ci_iv.mid):+.7f}j | mp:|lam| in [{fmt_floor(mp_lo_f(lom), 7)}, {fmt_ceil(mp_hi_f(him), 7)}] "
            f"(r<={fmt_ceil_sci(mp_hi_f(tr_iv), 2)}) | Arb:[{fmt_floor(arb_lo_f(lom_a), 7)}, {fmt_ceil(arb_hi_f(him_a), 7)}]"
        )

    if mode == "pf":
        rho_mp_iv = max(d[5] for d in disks_mp)
        rho_arb_iv = arb(0)
        for d in disks_arb:
            rho_arb_iv = arb_max_ub(rho_arb_iv, d[5])
        ok = (rho_mp_iv < m_iv(1).a) and arb_lt(rho_arb_iv, arb(1))
        rho_mp_f = mp_hi_f(rho_mp_iv)
        rho_arb_f = arb_hi_f(rho_arb_iv)
        op_mp = "< 1" if rho_mp_f < 1.0 else ">= 1"
        op_arb = "< 1" if rho_arb_f < 1.0 else ">= 1"
        print(f">>> EXPONENTIAL STABILITY CHECK: rho_mp <= {fmt_ceil(rho_mp_f, 7)} ({op_mp}), rho_arb <= {fmt_ceil(rho_arb_f, 7)} ({op_arb}) : {'PASS' if ok else 'FAIL'} <<<")
        require(ok, f"Spectral stability failed for {tid}")
        return {"mode": mode, "rho_mp": rho_mp_f, "rho_arb": rho_arb_f, "pass": True}
    if mode == "saddle":
        u_lo_mp, u_hi_mp = disks_mp[0][4], disks_mp[0][5]
        s_hi_mp = max(d[5] for d in disks_mp[1:])
        u_lo_a, u_hi_a = disks_arb[0][4], disks_arb[0][5]
        s_hi_a = arb(0)
        for d in disks_arb[1:]:
            s_hi_a = arb_max_ub(s_hi_a, d[5])
        re_lo_mp = (disks_mp[0][1] - disks_mp[0][3]).a
        re_lo_arb = (disks_arb[0][1] - disks_arb[0][3]).lower()
        ok = (
            (u_lo_mp > m_iv(1).b)
            and (s_hi_mp < m_iv(1).a)
            and arb_gt(u_lo_a, arb(1))
            and arb_lt(s_hi_a, arb(1))
            and (re_lo_mp > m_iv(1).b)
            and arb_gt(re_lo_arb, arb(1))
        )
        print(
            f">>> CODIM-1 SADDLE CHECK: lam_1 in [{fmt_floor(mp_lo_f(u_lo_mp), 7)}, {fmt_ceil(mp_hi_f(u_hi_mp), 7)}] "
            f"(Arb [{fmt_floor(arb_lo_f(u_lo_a), 7)}, {fmt_ceil(arb_hi_f(u_hi_a), 7)}], Re_lo={fmt_floor(arb_lo_f(re_lo_arb), 7)} {'> 1' if arb_gt(re_lo_arb, arb(1)) else '<= 1'}), "
            f"max|lam_{{2..8}}| <= {fmt_ceil(mp_hi_f(s_hi_mp), 7)} {'< 1' if s_hi_mp < m_iv(1).a else '>= 1'} : {'PASS' if ok else 'FAIL'} <<<"
        )
        require(ok, f"Saddle certification failed for {tid}")
        return {
            "mode": mode,
            "lam1_lo_mp": mp_lo_f(u_lo_mp),
            "lam1_hi_mp": mp_hi_f(u_hi_mp),
            "lam1_lo_arb": arb_lo_f(u_lo_a),
            "lam1_hi_arb": arb_hi_f(u_hi_a),
            "re_lo_mp": mp_lo_f(re_lo_mp),
            "re_lo_arb": arb_lo_f(re_lo_arb),
            "rest_ub_mp": mp_hi_f(s_hi_mp),
            "rest_ub_arb": arb_hi_f(s_hi_a),
            "pass": True,
        }
    if mode == "bouligand_unstable":
        u_lo_mp, u_hi_mp = disks_mp[0][4], disks_mp[0][5]
        s_hi_mp = max(d[5] for d in disks_mp[1:])
        u_lo_a, u_hi_a = disks_arb[0][4], disks_arb[0][5]
        s_hi_a = arb(0)
        for d in disks_arb[1:]:
            s_hi_a = arb_max_ub(s_hi_a, d[5])
        re_lo_mp = (disks_mp[0][1] - disks_mp[0][3]).a
        re_lo_arb = (disks_arb[0][1] - disks_arb[0][3]).lower()
        isolated = (u_lo_mp > s_hi_mp) and arb_gt(u_lo_a, s_hi_a)
        nonlead_contractive = (s_hi_mp < m_iv(1).a) and arb_lt(s_hi_a, arb(1))

        # Arb 160-bit eigenvector enclosure + opening/closing cone sign checks
        idx0 = disks_arb[0][6]
        c_re0 = disks_arb[0][1]
        tot_r0 = disks_arb[0][3]
        lam_ball = acb(c_re0, arb(0)) + acb(arb(0, tot_r0.upper()), arb(0, tot_r0.upper()))
        sub_idx = [k for k in range(8) if k != idx0]
        A7 = acb_mat(7, 7)
        b7 = acb_mat(7, 1)
        for r_i, i in enumerate(sub_idx):
            b7[r_i, 0] = -D_acb[i, idx0]
            for c_j, j in enumerate(sub_idx):
                A7[r_i, c_j] = D_acb[i, j] - (lam_ball if i == j else acb(0))
        try:
            u7 = A7.inv() * b7
        except ZeroDivisionError as exc:
            raise VerificationError(f"{tid}: Arb eigenvector enclosure matrix A7 is singular over spectral ball") from exc
        v1 = []
        for row_i in range(8):
            val = V_acb[row_i, idx0]
            for r_i, j in enumerate(sub_idx):
                val = val + u7[r_i, 0] * V_acb[row_i, j]
            v1.append(val)
        v_Ta2 = v1[6]
        ta2_nonzero_arb = not v_Ta2.real.contains(0)
        sgn = arb(-1) if float(v_Ta2.real.mid()) > 0.0 else arb(1)
        v1_cone = [v1[i] * acb(sgn, arb(0)) for i in range(8)]
        open_cone_ok_arb = arb_lt(v1_cone[6].real, arb(0))

        require(pre_uoff_arb is not None and pre_uoff_mp is not None, f"{tid}: missing pre-closing Jacobian matrix for closing-time sign check")
        w_Ta2 = acb(0)
        for j in range(8):
            w_Ta2 = w_Ta2 + acb(pre_uoff_arb[6, j], arb(0)) * v1_cone[j]
        close_cone_ok_arb = arb_gt(w_Ta2.real, arb(0))

        # Independent 50-digit mpmath.iv eigenvector enclosure + opening/closing cone sign checks
        idx0_mp = disks_mp[0][6]
        c_re0_mp = disks_mp[0][1]
        tot_r0_mp = disks_mp[0][3]
        lam_ball_mp = (c_re0_mp + m_iv(-tot_r0_mp.b, tot_r0_mp.b), m_iv(-tot_r0_mp.b, tot_r0_mp.b))
        sub_idx_mp = [k for k in range(8) if k != idx0_mp]
        A7_mp = [[None] * 7 for _ in range(7)]
        b7_mp = [None] * 7
        for r_i, i in enumerate(sub_idx_mp):
            b7_mp[r_i] = (-D_mp[i][idx0_mp][0], -D_mp[i][idx0_mp][1])
            for c_j, j in enumerate(sub_idx_mp):
                A7_mp[r_i][c_j] = m_csub(D_mp[i][j], lam_ball_mp) if i == j else D_mp[i][j]
        u7_mp = mp_complex_solve_7x7_rigorous(A7_mp, b7_mp, ctx=f"{tid}_mp_eigvec")
        v1_mp = []
        for row_i in range(8):
            val_m = V_mp[row_i][idx0_mp]
            for r_i, j in enumerate(sub_idx_mp):
                val_m = m_cadd(val_m, m_cmul(u7_mp[r_i], V_mp[row_i][j]))
            v1_mp.append(val_m)
        v_Ta2_mp = v1_mp[6][0]
        ta2_nonzero_mp = (v_Ta2_mp.a > m_iv(0).b) or (v_Ta2_mp.b < m_iv(0).a)
        sgn_mp = (m_iv(-1), m_iv(0)) if v_Ta2_mp.mid > 0 else (m_iv(1), m_iv(0))
        v1_cone_mp = [m_cmul(v1_mp[i], sgn_mp) for i in range(8)]
        open_cone_ok_mp = v1_cone_mp[6][0].b < m_iv(0).a
        w_Ta2_mp = (m_iv(0), m_iv(0))
        for j in range(8):
            w_Ta2_mp = m_cadd(w_Ta2_mp, m_cmul((pre_uoff_mp[6][j], m_iv(0)), v1_cone_mp[j]))
        close_cone_ok_mp = w_Ta2_mp[0].a > m_iv(0).b

        ok = (
            isolated
            and nonlead_contractive
            and (u_lo_mp > m_iv(1).b)
            and arb_gt(u_lo_a, arb(1))
            and (re_lo_mp > m_iv(1).b)
            and arb_gt(re_lo_arb, arb(1))
            and ta2_nonzero_arb
            and open_cone_ok_arb
            and close_cone_ok_arb
            and ta2_nonzero_mp
            and open_cone_ok_mp
            and close_cone_ok_mp
        )
        open_ok_both = open_cone_ok_arb and open_cone_ok_mp
        close_ok_both = close_cone_ok_arb and close_cone_ok_mp
        print(
            f"  Opening-time ray v1_cone[Ta2] in Arb:[{fmt_floor(arb_lo_f(v1_cone[6].real), 6, True)}, {fmt_ceil(arb_hi_f(v1_cone[6].real), 6, True)}] "
            f"| mp:[{fmt_floor(mp_lo_f(v1_cone_mp[6][0]), 6, True)}, {fmt_ceil(mp_hi_f(v1_cone_mp[6][0]), 6, True)}] "
            f"{'< 0' if open_ok_both else '(NOT < 0)'} (ok={open_ok_both})"
        )
        print(
            f"  Closing-time ray (M_pre_uoff*v1_cone)[Ta2] in Arb:[{fmt_floor(arb_lo_f(w_Ta2.real), 6, True)}, {fmt_ceil(arb_hi_f(w_Ta2.real), 6, True)}] "
            f"| mp:[{fmt_floor(mp_lo_f(w_Ta2_mp[0]), 6, True)}, {fmt_ceil(mp_hi_f(w_Ta2_mp[0]), 6, True)}] "
            f"{'> 0' if close_ok_both else '(NOT > 0)'} (ok={close_ok_both})"
        )
        print(
            f">>> BOULIGAND SYNC INSTABILITY CHECK (CONES {{1<2}} & {{2<1}} BY Z2): "
            f"lam_perp in [{fmt_floor(mp_lo_f(u_lo_mp), 7)}, {fmt_ceil(mp_hi_f(u_hi_mp), 7)}] (Re_lo={fmt_floor(arb_lo_f(re_lo_arb), 7)} {'> 1' if arb_gt(re_lo_arb, arb(1)) else '<= 1'}), "
            f"max|lam_{{2..8}}| <= {fmt_ceil(mp_hi_f(s_hi_mp), 7)} {'< 1' if s_hi_mp < m_iv(1).a else '>= 1'} : {'PASS' if ok else 'FAIL'} <<<"
        )
        require(ok, f"Bouligand instability certification failed for {tid}")
        return {
            "mode": mode,
            "lam_lo_mp": mp_lo_f(u_lo_mp),
            "lam_hi_mp": mp_hi_f(u_hi_mp),
            "lam_lo_arb": arb_lo_f(u_lo_a),
            "lam_hi_arb": arb_hi_f(u_hi_a),
            "re_lo_mp": mp_lo_f(re_lo_mp),
            "re_lo_arb": arb_lo_f(re_lo_arb),
            "rest_ub_mp": mp_hi_f(s_hi_mp),
            "rest_ub_arb": arb_hi_f(s_hi_a),
            "v1_cone_Ta2_lo": arb_lo_f(v1_cone[6].real),
            "v1_cone_Ta2_hi": arb_hi_f(v1_cone[6].real),
            "v1_cone_Ta2_lo_mp": mp_lo_f(v1_cone_mp[6][0]),
            "v1_cone_Ta2_hi_mp": mp_hi_f(v1_cone_mp[6][0]),
            "w_uoff_Ta2_lo": arb_lo_f(w_Ta2.real),
            "w_uoff_Ta2_hi": arb_hi_f(w_Ta2.real),
            "w_uoff_Ta2_lo_mp": mp_lo_f(w_Ta2_mp[0]),
            "w_uoff_Ta2_hi_mp": mp_hi_f(w_Ta2_mp[0]),
            "pass": True,
        }
    raise VerificationError(f"Unknown spectral mode: {mode}")


# ---------------------------------------------------------------------------
# PART C: Theorem T3C-2 All-4-Cone Common Quadratic Lyapunov (160b Arb + 50d mpmath.iv)
# ---------------------------------------------------------------------------
L_WITNESS_8X8 = [
    [1.00312731585998738e+00, 8.09611021364145013e-03, -7.73355168147848819e-03, 5.10462517372502200e-02, 6.56248201503927767e-03, 3.34000532472893755e-02, -7.83948296914698806e-02, -5.35512203601896039e-02],
    [0.00000000000000000e+00, 1.58906288889818148e+00, -8.38822808047553076e-02, 7.43197368528434654e-01, -9.05634198084959374e-01, 3.89851480967774666e-01, -1.01260778917750272e+00, -7.45261497546451768e-01],
    [0.00000000000000000e+00, 0.00000000000000000e+00, 1.00625440026919377e+00, -9.08737841954200404e-02, 3.35601019059959607e-02, -5.51021353806558992e-02, 1.33741162224145949e-01, 9.37783177107242572e-02],
    [0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 1.29466594755354913e+00, -2.59554866044682364e-01, 3.10261431784431274e-01, -7.60049277225454567e-01, -5.36668737249351713e-01],
    [0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 1.22543064892609932e+00, -6.55988972383278607e-02, 1.95865130771861268e-01, 1.56837662709382236e-01],
    [0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 1.06854732131334584e+00, -3.19017482234041638e-01, -2.22074767584571675e-01],
    [0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 1.31181766440863212e+00, 3.83791990191524879e-01],
    [0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 0.00000000000000000e+00, 1.09782368528973029e+00],
]


def build_proj(f, idx):
    M = arb_mat(9, 9)
    for i in range(9):
        for j in range(9):
            val = arb(1) if i == j else arb(0)
            if j == idx:
                val = val - f[i] / f[idx]
            M[i, j] = val
    for j in range(9):
        M[idx, j] = arb(0)
    return M


def parse_theorem_arcs_exact(th):
    arcs = []
    for k, a in enumerate(th["arcs"]):
        u0 = parse_valve_int(a["u0"], f"{th["id"]}.arc[{k}].u0")
        u1 = parse_valve_int(a["u1"], f"{th["id"]}.arc[{k}].u1")
        c_q = parse_rat_exact(a["c"], f"{th["id"]}.arc[{k}].c")
        u0_n = parse_valve_int(a["u0_next"], f"{th["id"]}.arc[{k}].u0_next")
        u1_n = parse_valve_int(a["u1_next"], f"{th["id"]}.arc[{k}].u1_next")
        c_nq = parse_rat_exact(a["c_next"], f"{th["id"]}.arc[{k}].c_next")
        gidx = a["guard_idx"]
        gdir = a["guard_dir"]
        require(type(gidx) is int and gidx in (0, 3, 7), f"{th["id"]}.arc[{k}]: invalid guard_idx {gidx!r}")
        require(type(gdir) is int and gdir in (-1, +1), f"{th["id"]}.arc[{k}]: invalid guard_dir {gdir!r}")
        gval_q = parse_rat_exact(a["guard_val"], f"{th["id"]}.arc[{k}].guard_val")
        sym_uoff = a["simultaneous_u_off"]
        require(type(sym_uoff) is bool, f"{th["id"]}.arc[{k}]: simultaneous_u_off must be bool")
        target = (str(a["guard_name"]), gidx, gval_q, gdir)
        arcs.append((u0, u1, c_q, u0_n, u1_n, c_nq, target, sym_uoff))
    return arcs


def certify_t3c2_all4_cones(cert_path=None, cpp_j_path=None, L_override=None, scale_override=None, inflate_override=None, Q_override=None):
    _sync_mp_prec()
    flint_ctx.prec = 160
    if cert_path is None:
        cert_path = pathlib.Path(__file__).resolve().parent.parent / "receipts" / "certificates" / "krawczyk_certificates.json"
    cert, par = load_cert_theorems_arb(cert_path)
    th_list = [th for th in cert["theorems"] if th["id"] == "T3C-2"]
    require(len(th_list) == 1, "T3C-2 certificate entry missing or duplicated")
    th = th_list[0]
    require(th["kind"] == "sync_4d", "T3C-2 certificate must have kind=sync_4d")
    law_cfg_q = validate_law_cfg_exact(th["law"], "T3C-2.law")
    law_type, P_low_q, P_mid_q, P_high_q = law_cfg_q
    c_init_q = parse_rat_exact(th["c_init"], "T3C-2.c_init")
    c_init_a = frac_to_arb(c_init_q)
    arcs = parse_theorem_arcs_exact(th)
    validate_itinerary_sync_arb(arcs, law_cfg_q, c_init_q)

    require(isinstance(th.get("center"), list) and isinstance(th.get("rad"), list), "T3C-2 center/rad must be JSON arrays")
    y4 = [parse_strict_number(v, f"T3C-2.center[{i}]") for i, v in enumerate(th["center"])]
    rad4 = [parse_strict_number(v, f"T3C-2.rad[{i}]", require_positive=True) for i, v in enumerate(th["rad"])]
    require(len(y4) == 4 and len(rad4) == 4, "Invalid T3C-2 center/rad length")

    def eval_4cones(r4):
        xc = [arb(y4[0]), arb(y4[1]), arb(y4[2]), arb(5), arb(y4[3]), arb(y4[1]), arb(y4[2]), arb(5), arb(y4[3])]
        r0 = [arb(0, r4[0]), arb(0, r4[1]), arb(0, r4[2]), arb(0), arb(0, r4[3]), arb(0), arb(0), arb(0), arb(0)]
        st = ArbLohner(xc, r0)
        st.M[5, 1] = arb(1)
        st.M[6, 2] = arb(1)
        st.M[8, 4] = arb(1)

        b0 = st.box()
        f10_0, _ = arb_eval_f_J(b0, 1, 0, c_init_a, par)
        require(arb_gt(f10_0[7], arb(0)), "Initial Bouligand gap slope f10[7] not strictly positive")
        M_same = build_proj(f10_0, 7)
        M_swap = arb_mat(M_same)

        def step_all(s, ms, mw, u0, u1, c_a, h_a):
            Yc = arb_rough_enclosure(s.xc, u0, u1, c_a, h_a, par)
            jc = arb_taylor_ode(s.xc, u0, u1, c_a, 5, par)
            jyc = arb_taylor_ode(Yc, u0, u1, c_a, 6, par)
            xc_n = arb_eval_jet(jc, 5, h_a, jyc)
            xb = s.box()
            Yt = arb_rough_enclosure(xb, u0, u1, c_a, h_a, par)
            E = arb_step_var_taylor5(xb, Yt, u0, u1, c_a, h_a, h_a, par)
            s.M = E * s.M
            ms = E * ms
            mw = E * mw
            rn = [arb(0)] * 9
            for i in range(9):
                ss = sum((E[i, j] * s.rem[j] for j in range(9)), arb(0))
                m = arb(xc_n[i].mid())
                s.xc[i] = m
                rn[i] = ss + (xc_n[i] - m)
            s.rem = rn
            return ms, mw, Yt

        for arc in arcs:
            u0, u1, c_q = arc[0], arc[1], arc[2]
            c_a = frac_to_arb(c_q)
            _, gidx, gthr_q, gdir = arc[6]
            gthr = frac_to_arb(gthr_q)
            is_uoff = arc[7]
            all_gs = active_guards_arb(u0, u1, c_q, law_type, P_low_q, P_mid_q, P_high_q, sym_mode=True)
            check_other_guards_arb(st.box(), all_gs, gidx, gdir)
            require(strictly_before_arb(st.box()[gidx], gthr, gdir), "T3C-2 4-cone: box not strictly before guard at arc start")
            h_a = arb(0.25)
            t_acc_c4 = arb(0)
            arc_done_c4 = False
            while arb_lt(t_acc_c4, arb(700)):
                st_n = st.copy()
                ms_n, mw_n, Yt = step_all(st_n, M_same, M_swap, u0, u1, c_a, h_a)
                if strictly_before_arb(Yt[gidx], gthr, gdir):
                    check_other_guards_arb(Yt, all_gs, gidx, gdir)
                    st, M_same, M_swap = st_n, ms_n, mw_n
                    t_acc_c4 = t_acc_c4 + h_a
                    continue
                for hf in (1.0 / 32.0, 1.0 / 256.0, 1.0 / 2048.0, 1.0 / 16384.0):
                    hf_a = arb(hf)
                    while True:
                        st_t = st.copy()
                        ms_t, mw_t, Ys = step_all(st_t, M_same, M_swap, u0, u1, c_a, hf_a)
                        if strictly_before_arb(Ys[gidx], gthr, gdir):
                            check_other_guards_arb(Ys, all_gs, gidx, gdir)
                            st, M_same, M_swap = st_t, ms_t, mw_t
                            t_acc_c4 = t_acc_c4 + hf_a
                        else:
                            break
                require(strictly_before_arb(st.box()[gidx], gthr, gdir), "T3C-2 4-cone: box touched guard before crossing bracket")
                dt_br = 1.0 / 16384.0
                crossed = False
                Yc = None
                for _ in range(300):
                    st_e = st.copy()
                    _, _, Yc = step_all(st_e, M_same, M_swap, u0, u1, c_a, arb(dt_br))
                    if strictly_past_arb(st_e.box()[gidx], gthr, gdir):
                        crossed = True
                        break
                    dt_br *= 1.5
                require(crossed and Yc is not None, "Failed to bracket crossing in T3C-2 4-cone integration")
                check_other_guards_arb(Yc, all_gs, gidx, gdir)
                fm, _ = arb_eval_f_J(Yc, u0, u1, c_a, par)
                slope = fm[gidx]
                trans_ok = arb_gt(slope, arb(0)) if gdir > 0 else arb_lt(slope, arb(0))
                require(trans_ok, "Grazing in T3C-2 4-cone integration")

                Yc_br = arb_rough_enclosure(st.xc, u0, u1, c_a, arb(dt_br), par)
                jc = arb_taylor_ode(st.xc, u0, u1, c_a, 5, par)
                jyc = arb_taylor_ode(Yc_br, u0, u1, c_a, 6, par)
                dt_c = arb(0).union(arb(dt_br))
                for _ in range(14):
                    dm = arb(dt_c.mid())
                    xm = arb_eval_jet(jc, 5, dm, jyc)
                    dt_c = dt_c.intersection(dm - (xm[gidx] - gthr) / slope)
                xc_hit = arb_eval_jet(jc, 5, dt_c, jyc)
                E_cross = arb_step_var_taylor5(st.box(), Yc, u0, u1, c_a, arb(0).union(arb(dt_br)), arb(dt_br), par)

                P_g = build_proj(fm, gidx)
                DH_same = P_g * E_cross
                st.M = DH_same * st.M
                M_same = DH_same * M_same
                if is_uoff:
                    P_ta1 = build_proj(fm, 7)
                    M_swap = (P_ta1 * E_cross) * M_swap
                else:
                    M_swap = DH_same * M_swap

                rn = [arb(0)] * 9
                for i in range(9):
                    ss = sum((DH_same[i, j] * st.rem[j] for j in range(9)), arb(0))
                    m = arb(xc_hit[i].mid())
                    st.xc[i] = m
                    rn[i] = ss + (xc_hit[i] - m)
                tm = arb(gthr.mid())
                st.xc[gidx] = tm
                rn[gidx] = gthr - tm
                st.rem = rn

                if is_uoff:
                    bh = st.box()
                    f01, _ = arb_eval_f_J(bh, 0, 1, c_a, par)
                    f10, _ = arb_eval_f_J(bh, 1, 0, c_a, par)
                    require(arb_lt(f01[7], arb(0)) and arb_lt(f10[3], arb(0)), "Non-transverse u_off gap in T3C-2")
                    M_same = build_proj(f01, 7) * M_same
                    M_swap = build_proj(f10, 3) * M_swap
                arc_done_c4 = True
                break
            require(arc_done_c4, "T3C-2 4-cone: arc exceeded 700s time limit without crossing")

        bf = st.box()
        fy4 = [bf[SEC4[i]] for i in range(4)]
        J4 = arb_mat(4, 4)
        for i in range(4):
            for j in range(4):
                J4[i, j] = st.M[SEC4[i], SEC4[j]]
        return fy4, J4, bf, M_same, M_swap

    fy_pt, _, _, _, _ = eval_4cones([0.0] * 4)
    _, J4_bx, bf, M_same, M_swap = eval_4cones(rad4)

    # Verify 4D Krawczyk fixed-point inclusion on the EXACT same certificate box in BOTH 160-bit Arb AND 50-digit mpmath.iv
    I4 = arb_mat(4, 4)
    for i in range(4):
        I4[i, i] = arb(1)
    DF4 = np.array([[float((I4[i, j] - J4_bx[i, j]).mid()) for j in range(4)] for i in range(4)])
    A4_np = np.linalg.inv(DF4)
    A4 = arb_mat(4, 4)
    for i in range(4):
        for j in range(4):
            A4[i, j] = arb(float(A4_np[i, j]))
    Mk = I4 - A4 * (I4 - J4_bx)
    norm_Mk_arb = arb(0)
    for i in range(4):
        rs = sum((abs(Mk[i, j]) * arb(rad4[j]) / arb(rad4[i]) for j in range(4)), arb(0))
        norm_Mk_arb = arb_max_ub(norm_Mk_arb, rs)
    rad4_a = [arb(0, rad4[i]) for i in range(4)]
    res4 = [arb(y4[i]) - fy_pt[i] for i in range(4)]
    kok_arb = arb_lt(norm_Mk_arb, arb(1))
    incl_arb = arb(0)
    for i in range(4):
        t1 = sum((-A4[i, k] * res4[k] for k in range(4)), arb(0))
        t2 = sum((Mk[i, k] * rad4_a[k] for k in range(4)), arb(0))
        K_off = t1 + t2
        incl_arb = arb_max_ub(incl_arb, abs(K_off) / arb(rad4[i]))
        if not (arb_gt(K_off, -arb(rad4[i])) and arb_lt(K_off, arb(rad4[i]))):
            kok_arb = False

    # Independent 50-digit mpmath.iv 4D Krawczyk derivative norm + residual + componentwise box inclusion
    J4_mp = [[arb_to_mp_iv(J4_bx[i, j]) for j in range(4)] for i in range(4)]
    fy_pt_mp = [arb_to_mp_iv(fy_pt[i]) for i in range(4)]
    A4_mp = [[m_iv(float(A4_np[i, j])) for j in range(4)] for i in range(4)]
    y4_mp = [m_iv(y4[i]) for i in range(4)]
    r4_mp = [m_iv(rad4[i]) for i in range(4)]
    rad4_iv_mp = [m_iv(-rad4[i], rad4[i]) for i in range(4)]
    Mk_mp = [[m_iv(0) for _ in range(4)] for _ in range(4)]
    norm_Mk_mp = m_iv(0)
    for i in range(4):
        rs_mp = m_iv(0)
        for j in range(4):
            s_ij = m_iv(0)
            for k in range(4):
                id_kj = m_iv(1) if k == j else m_iv(0)
                s_ij = s_ij + A4_mp[i][k] * (id_kj - J4_mp[k][j])
            Mk_mp[i][j] = (m_iv(1) if i == j else m_iv(0)) - s_ij
            rs_mp = rs_mp + abs(Mk_mp[i][j]) * r4_mp[j] / r4_mp[i]
        if rs_mp.b > norm_Mk_mp.b:
            norm_Mk_mp = m_iv(rs_mp.b)
    res4_mp = [y4_mp[i] - fy_pt_mp[i] for i in range(4)]
    kok_mp = norm_Mk_mp.b < m_iv(1).a
    incl_mp = m_iv(0)
    for i in range(4):
        t1_mp = sum((-A4_mp[i][k] * res4_mp[k] for k in range(4)), m_iv(0))
        t2_mp = sum((Mk_mp[i][k] * rad4_iv_mp[k] for k in range(4)), m_iv(0))
        K_off_mp = t1_mp + t2_mp
        ratio_mp = abs(K_off_mp) / r4_mp[i]
        if ratio_mp.b > incl_mp.b:
            incl_mp = m_iv(ratio_mp.b)
        if not (K_off_mp.a > (-r4_mp[i]).b and K_off_mp.b < r4_mp[i].a):
            kok_mp = False
    kok = kok_arb and kok_mp
    require(
        kok,
        f"T3C-2 exact-box 4D Krawczyk check failed (Arb deriv={arb_hi_f(norm_Mk_arb):.6f} incl={arb_hi_f(incl_arb):.6f}, "
        f"mp deriv={mp_hi_f(norm_Mk_mp):.6f} incl={mp_hi_f(incl_mp):.6f})",
    )

    c_term_a = frac_to_arb(arcs[-1][2])
    f00, _ = arb_eval_f_J(bf, 0, 0, c_term_a, par)
    require(arb_gt(f00[7], arb(0)), "Final R_flip slope f00[7] not strictly positive")
    R_flip = arb_mat(8, 8)
    for i in range(8):
        si = S9_MAP[SEC8[i]]
        for j in range(8):
            sj = SEC8[j]
            val = arb(1) if si == sj else arb(0)
            if sj == 7:
                val = val - f00[si] / f00[7]
            R_flip[i, j] = val

    J_same_stay = arb_mat(8, 8)
    J_swap_stay = arb_mat(8, 8)
    for i in range(8):
        for j in range(8):
            J_same_stay[i, j] = M_same[SEC8[i], SEC8[j]]
            J_swap_stay[i, j] = M_swap[SEC8[i], SEC8[j]]
    J_same_flip = R_flip * J_same_stay
    J_swap_flip = R_flip * J_swap_stay

    if cpp_j_path is not None:
        _, _, J_cpp = load_J_both(cpp_j_path)
        for i in range(8):
            for j in range(8):
                require(J_same_stay[i, j].overlaps(J_cpp[i, j]), f"T3C-2 C++/Arb Jacobian mismatch at ({i},{j})")

    L_mat = L_WITNESS_8X8 if L_override is None else L_override
    L_arb = arb_mat(8, 8)
    for i in range(8):
        for j in range(8):
            L_arb[i, j] = arb(float(L_mat[i][j]))
    Linv_arb = L_arb.inv()

    raw_mats = [
        ("J_same_stay", J_same_stay),
        ("J_same_flip", J_same_flip),
        ("J_swap_stay", J_swap_stay),
        ("J_swap_flip", J_swap_flip),
    ]
    mats_arb = []
    for nm_m, M_orig in raw_mats:
        M_use = arb_mat(M_orig)
        if scale_override is not None:
            sc_a = arb(float(scale_override))
            for i in range(8):
                for j in range(8):
                    M_use[i, j] = M_use[i, j] * sc_a
        if inflate_override is not None:
            inf_a = arb(0, float(inflate_override))
            for i in range(8):
                for j in range(8):
                    M_use[i, j] = M_use[i, j] + inf_a
        mats_arb.append((nm_m, M_use))

    def mp_mat_mul(A, B):
        return [[sum((A[i][k] * B[k][j] for k in range(8)), m_iv(0)) for j in range(8)] for i in range(8)]

    def mp_mat_T(A):
        return [[A[j][i] for j in range(8)] for i in range(8)]

    def mp_rigorous_inv(V_np):
        R_np = np.linalg.inv(V_np)
        V_m = [[m_iv(float(V_np[i, j])) for j in range(8)] for i in range(8)]
        R_m = [[m_iv(float(R_np[i, j])) for j in range(8)] for i in range(8)]
        RV = mp_mat_mul(R_m, V_m)
        normE = m_iv(0)
        normR = m_iv(0)
        for i in range(8):
            rsE = sum((abs((m_iv(1) if i == j else m_iv(0)) - RV[i][j]) for j in range(8)), m_iv(0))
            rsR = sum((abs(R_m[i][j]) for j in range(8)), m_iv(0))
            if rsE.b > normE.b:
                normE = m_iv(rsE.b)
            if rsR.b > normR.b:
                normR = m_iv(rsR.b)
        require(normE.b < m_iv("0.01").a, f"mpmath.iv inversion residual too large: {normE}")
        err = (normE / (m_iv(1) - normE)) * normR
        eb = m_iv(-err.b, err.b)
        return V_m, [[R_m[i][j] + eb for j in range(8)] for i in range(8)]

    L_np = np.array(L_mat, dtype=float)
    L_mp, Linv_mp = mp_rigorous_inv(L_np)

    print("\n=== ALL 4 BOULIGAND SUBDIFFERENTIAL PIECES AT DB=0.22 [1.28, 1.72] (160-BIT ARB + 50-DIGIT mpmath.iv) ===")
    print(f"  Exact certificate box 4D Krawczyk deriv ||I-A(I-J4)||_w <= {fmt_ceil(arb_hi_f(norm_Mk_arb), 6)} (Arb) / {fmt_ceil(mp_hi_f(norm_Mk_mp), 6)} (mp) "
          f"| normalized inclusion <= {fmt_ceil(arb_hi_f(incl_arb), 6)} (Arb) / {fmt_ceil(mp_hi_f(incl_mp), 6)} (mp) < 1 -> PASS")
    norms_arb = {}
    norms_mp = {}
    for nm, M_a in mats_arb:
        # Backend 1: 160-bit Arb
        A = L_arb * M_a * Linv_arb
        G = A.transpose() * A
        if Q_override is not None:
            Q = np.array(Q_override, dtype=float)
        else:
            G_m = np.array([[float(G[i, j].mid()) for j in range(8)] for i in range(8)])
            G_m = 0.5 * (G_m + G_m.T)
            _, Q = np.linalg.eigh(G_m)
        Q_a = arb_mat(8, 8)
        for i in range(8):
            for j in range(8):
                Q_a[i, j] = arb(float(Q[i, j]))
        try:
            H = Q_a.inv() * G * Q_a
        except ZeroDivisionError as exc:
            raise VerificationError(f"T3C-2: similarity eigenvector matrix Q_a singular for {nm}") from exc
        ub = arb(0)
        for i in range(8):
            rad_i = sum((arb_cabs_ub(H[i, j]) for j in range(8) if j != i), arb(0))
            cand = H[i, i] + rad_i
            ub = arb_max_ub(ub, cand)
        norm_arb_iv = ub.sqrt()
        n2_arb = arb_hi_f(norm_arb_iv)
        norms_arb[nm] = n2_arb

        # Backend 2: 50-digit mpmath.iv via lossless 169-bit directed conversion
        M_mp = [[arb_to_mp_iv(M_a[i, j]) for j in range(8)] for i in range(8)]
        A_mp = mp_mat_mul(mp_mat_mul(L_mp, M_mp), Linv_mp)
        G_mp = mp_mat_mul(mp_mat_T(A_mp), A_mp)
        Q_mp, Qinv_mp = mp_rigorous_inv(Q)
        H_mp = mp_mat_mul(mp_mat_mul(Qinv_mp, G_mp), Q_mp)
        ub_mp = m_iv(0)
        for i in range(8):
            rad_mp = sum((m_iv(abs(H_mp[i][j]).b) for j in range(8) if j != i), m_iv(0))
            cand_mp = H_mp[i][i] + rad_mp
            if cand_mp.b > ub_mp.b:
                ub_mp = m_iv(cand_mp.b)
        norm_mp_iv = mp.iv.sqrt(ub_mp)
        n2_mp = mp_hi_f(norm_mp_iv)
        norms_mp[nm] = n2_mp

        c_ok = arb_lt(norm_arb_iv, arb(1)) and (norm_mp_iv.b < m_iv(1).a)
        print(f"  Common Lyapunov norm ||{nm}||_P <= {fmt_ceil(n2_arb, 7)} (Arb 160b) / {fmt_ceil(n2_mp, 7)} (mpmath.iv 50d) : {'PASS (< 1)' if c_ok else 'FAIL (>= 1)'}")
        require(
            arb_lt(norm_arb_iv, arb(1)) and (norm_mp_iv.b < m_iv(1).a),
            f"Common Lyapunov contraction failed for {nm}: arb={n2_arb}, mp={n2_mp}",
        )

    print(">>> ALL 4 BOULIGAND CONES CERTIFIED CONTRACTIVE IN ONE COMMON NORM (DUAL-BACKEND ARB + MPMATH.IV): PASS <<<")
    return {
        "krawczyk_norm": max(arb_hi_f(norm_Mk_arb), mp_hi_f(norm_Mk_mp)),
        "krawczyk_norm_arb": arb_hi_f(norm_Mk_arb),
        "krawczyk_norm_mp": mp_hi_f(norm_Mk_mp),
        "krawczyk_inclusion_arb": arb_hi_f(incl_arb),
        "krawczyk_inclusion_mp": mp_hi_f(incl_mp),
        "norms_arb": norms_arb,
        "norms_mp": norms_mp,
        "max_norm": max(max(norms_arb.values()), max(norms_mp.values())),
        "pass": True,
    }


def intervals_overlap(lo1, hi1, lo2, hi2, ctx="overlap"):
    a1, b1 = validate_finite_interval(lo1, hi1, f"{ctx}[1]")
    a2, b2 = validate_finite_interval(lo2, hi2, f"{ctx}[2]")
    return max(a1, a2) <= min(b1, b2)


def _check_law_exact_equal(c_law, ref_law, tid):
    require(isinstance(c_law, dict), f"C++17 summary {tid}.law missing or not object")
    require(c_law.get("type") == ref_law.get("type"), f"C++17 summary {tid}.law.type mismatch: {c_law.get('type')!r} != {ref_law.get('type')!r}")
    for key in ("P_low", "P_mid", "P_high"):
        require(
            parse_rat_exact(c_law.get(key), f"cpp.{tid}.law.{key}") == parse_rat_exact(ref_law.get(key), f"cert.{tid}.law.{key}"),
            f"C++17 summary {tid}.law.{key} mismatch: {c_law.get(key)!r} != {ref_law.get(key)!r}",
        )


def _check_spec_arcs_exact_equal(c_arcs, ref_arcs, tid):
    require(isinstance(c_arcs, list) and len(c_arcs) == len(ref_arcs), f"C++17 summary {tid}.spec_arcs length mismatch")
    for idx, (ca, ra) in enumerate(zip(c_arcs, ref_arcs)):
        require(isinstance(ca, dict), f"C++17 summary {tid}.spec_arcs[{idx}] not object")
        for ikey in ("u0", "u1", "u0_next", "u1_next", "guard_idx", "guard_dir"):
            require(type(ca.get(ikey)) is int and ca.get(ikey) == ra.get(ikey),
                    f"C++17 summary {tid}.spec_arcs[{idx}].{ikey} mismatch: {ca.get(ikey)!r} != {ra.get(ikey)!r}")
        for rkey in ("c", "c_next", "guard_val"):
            require(
                parse_rat_exact(ca.get(rkey), f"cpp.{tid}.spec_arcs[{idx}].{rkey}") == parse_rat_exact(ra.get(rkey), f"cert.{tid}.arcs[{idx}].{rkey}"),
                f"C++17 summary {tid}.spec_arcs[{idx}].{rkey} mismatch",
            )
        require(type(ca.get("simultaneous_u_off")) is bool and ca.get("simultaneous_u_off") == ra.get("simultaneous_u_off"),
                f"C++17 summary {tid}.spec_arcs[{idx}].simultaneous_u_off mismatch")


def cross_check_cpp_vs_arb(cpp_dir, arb_ode_results, cert_obj=None, cert_path=None):
    cpp_dir = pathlib.Path(cpp_dir)
    summary_path = cpp_dir / "cpp_summary.json"
    require(summary_path.exists(), f"Missing C++17 summary file: {summary_path}")
    cpp = read_json_strict(summary_path)
    require("_meta" in cpp and isinstance(cpp["_meta"], dict), "C++17 summary missing _meta certificate header")
    meta = cpp["_meta"]
    require(meta.get("all_pass") is True, f"C++17 summary _meta.all_pass is not True: {meta.get('all_pass')!r}")
    require(meta.get("ran") == 7, f"C++17 summary expected ran=7 theorems, got {meta.get('ran')!r}")
    c_sha = meta.get("cert_sha256")
    require(isinstance(c_sha, str) and len(c_sha) == 64 and all(ch in "0123456789abcdef" for ch in c_sha),
            f"C++17 summary missing/malformed _meta.cert_sha256: {c_sha!r}")
    if cert_path is not None:
        exp_sha = hashlib.sha256(pathlib.Path(cert_path).read_bytes()).hexdigest()
        require(c_sha == exp_sha, f"C++17 summary _meta.cert_sha256 mismatch: {c_sha} != {exp_sha}")
    cpp_tids = {k for k in cpp.keys() if k != "_meta"}
    arb_tids = set(arb_ode_results.keys())
    expected_tids = {"T1A", "T1B", "T2", "T3A", "T3B", "T3C-1", "T3C-2"}
    require(cpp_tids == expected_tids, f"C++17 summary theorem-ID set mismatch: {sorted(cpp_tids)} != {sorted(expected_tids)}")
    require(arb_tids == expected_tids, f"Arb result theorem-ID set mismatch: {sorted(arb_tids)} != {sorted(expected_tids)}")
    th_by_id = {}
    if cert_obj is not None:
        meta_params = meta.get("parameters")
        require(isinstance(meta_params, dict), "C++17 summary missing _meta.parameters")
        cert_params = cert_obj["parameters"]
        require(set(meta_params.keys()) == set(cert_params.keys()), "C++17 parameter key set differs from certificate")
        for pk, pv in cert_params.items():
            require(
                parse_rat_exact(meta_params[pk], f"cpp.parameters.{pk}") == parse_rat_exact(pv, f"cert.parameters.{pk}"),
                f"C++17 parameter {pk} differs from certificate",
            )
        th_by_id = validate_cert_theorem_ids(cert_obj, expected_tids=expected_tids)
    j_files = {
        "T1A": "J_t1a_3lvl.txt",
        "T1B": "J_t1b_2lvl.txt",
        "T2": "J_t2_anti.txt",
        "T3A": "J_t3a_sync_3lvl.txt",
        "T3B": "J_t3b_sync_danfoss.txt",
        "T3C-1": "J_t3c_sync_db20.txt",
        "T3C-2": "J_t3c_sync_db22.txt",
    }
    jpre_files = {
        "T3A": "J_pre_uoff_t3a.txt",
        "T3B": "J_pre_uoff_t3b.txt",
        "T3C-1": "J_pre_uoff_t3c1.txt",
        "T3C-2": "J_pre_uoff_t3c2.txt",
    }
    print("\n=== CROSS-VERIFIER INTERVAL & 448+256 JACOBIAN OVERLAP CHECK (C++17 vs 128-BIT ARB) ===")
    total_j = 0
    total_jpre = 0
    for tid in ("T1A", "T1B", "T2", "T3A", "T3B", "T3C-1", "T3C-2"):
        require(tid in cpp and tid in arb_ode_results, f"Missing {tid} in cross-check")
        c = cpp[tid]
        a = arb_ode_results[tid]
        require(c.get("pass") is True, f"C++17 summary {tid}.pass is not True")
        kn_c = c.get("krawczyk_norm")
        require(isinstance(kn_c, (int, float)) and not isinstance(kn_c, bool) and math.isfinite(kn_c) and 0.0 <= kn_c < 1.0,
                f"C++17 summary {tid}.krawczyk_norm invalid: {kn_c!r}")
        dT_c = c.get("min_Tw_Te_closed_lo")
        require(isinstance(dT_c, (int, float)) and not isinstance(dT_c, bool) and math.isfinite(dT_c) and dT_c > 0.0,
                f"C++17 summary {tid}.min_Tw_Te_closed_lo invalid: {dT_c!r}")
        if tid in th_by_id:
            th_ref = th_by_id[tid]
            require(c.get("kind") == th_ref["kind"], f"C++17 summary {tid}.kind mismatch: {c.get('kind')!r} != {th_ref['kind']!r}")
            c_ctr = c.get("center")
            c_rad = c.get("rad")
            require(isinstance(c_ctr, list) and len(c_ctr) == len(th_ref["center"]), f"C++17 summary {tid}.center length mismatch")
            require(isinstance(c_rad, list) and len(c_rad) == len(th_ref["rad"]), f"C++17 summary {tid}.rad length mismatch")
            for k_idx, (cv, rv) in enumerate(zip(c_ctr, th_ref["center"])):
                require(isinstance(cv, (int, float)) and not isinstance(cv, bool) and float(cv) == float(rv),
                        f"C++17 summary {tid}.center[{k_idx}] mismatch: {cv!r} != {rv!r}")
            for k_idx, (cv, rv) in enumerate(zip(c_rad, th_ref["rad"])):
                require(isinstance(cv, (int, float)) and not isinstance(cv, bool) and float(cv) > 0.0 and float(cv) == float(rv),
                        f"C++17 summary {tid}.rad[{k_idx}] mismatch: {cv!r} != {rv!r}")
            require(
                parse_rat_exact(c.get("h_step"), f"cpp.{tid}.h_step") == parse_rat_exact(th_ref["h_step"], f"cert.{tid}.h_step"),
                f"C++17 summary {tid}.h_step mismatch",
            )
            _check_law_exact_equal(c.get("law"), th_ref["law"], tid)
            _check_spec_arcs_exact_equal(c.get("spec_arcs"), th_ref["arcs"], tid)
            if th_ref["kind"] == "orbit_8d":
                require(type(c.get("swap_at_end")) is bool and c.get("swap_at_end") == th_ref["swap_at_end"],
                        f"C++17 summary {tid}.swap_at_end mismatch")
                require(type(c.get("period_mult")) is int and c.get("period_mult") == th_ref["period_mult"],
                        f"C++17 summary {tid}.period_mult mismatch")
            else:
                require(
                    parse_rat_exact(c.get("c_init"), f"cpp.{tid}.c_init") == parse_rat_exact(th_ref["c_init"], f"cert.{tid}.c_init"),
                    f"C++17 summary {tid}.c_init mismatch",
                )
        t_ov = intervals_overlap(c["T_lo"], c["T_hi"], a["T_lo"], a["T_hi"], f"{tid}.T")
        w_ov = intervals_overlap(c["W_lo"], c["W_hi"], a["W_lo"], a["W_hi"], f"{tid}.W")
        p_ov = intervals_overlap(c["P_min"], c["P_max"], a["P_min"], a["P_max"], f"{tid}.P")
        require("D_closed" in c and "D_closed" in a and len(c["D_closed"]) == 2 and len(a["D_closed"]) == 2,
                f"Missing D_closed intervals for {tid}")
        for idx_case in (0, 1):
            d_lo_c, d_hi_c = validate_finite_interval(c["D_closed"][idx_case][0], c["D_closed"][idx_case][1], f"{tid}.D_cpp[{idx_case}]")
            require(d_lo_c > 0.0, f"C++17 summary {tid}.D_closed[{idx_case}] not strictly positive: [{d_lo_c}, {d_hi_c}]")
        d_ov = (
            intervals_overlap(c["D_closed"][0][0], c["D_closed"][0][1], a["D_closed"][0][0], a["D_closed"][0][1], f"{tid}.D0")
            and intervals_overlap(c["D_closed"][1][0], c["D_closed"][1][1], a["D_closed"][1][0], a["D_closed"][1][1], f"{tid}.D1")
        )
        require(d_ov, f"C++17 vs Arb D_closed overlap failed for {tid}")
        parse_strict_number(c.get("min_other_margin"), f"C++17 summary {tid}.min_other_margin", require_positive=True)
        if "arcs" in c:
            require(isinstance(c["arcs"], list), f"C++17 summary {tid}.arcs must be list")
            if c.get("kind") == "orbit_8d":
                require(len(c["arcs"]) > 0, f"C++17 summary {tid}.arcs must be non-empty list for orbit_8d")
            for a_i, arc_rec in enumerate(c["arcs"]):
                require(isinstance(arc_rec, dict), f"C++17 summary {tid}.arcs[{a_i}] must be object")
                tlo_c, _thi_c = validate_finite_interval(arc_rec.get("tau_lo"), arc_rec.get("tau_hi"), f"{tid}.arcs[{a_i}].tau")
                require(tlo_c > 0.0, f"C++17 summary {tid}.arcs[{a_i}].tau_lo not strictly positive: {tlo_c}")
        require("mr_star" in c and "mr_star" in a and isinstance(c["mr_star"], list) and len(c["mr_star"]) == 2 and len(a["mr_star"]) == 2,
                f"Missing mr_star intervals for {tid}")
        mr0_lo_c, _mr0_hi_c = validate_finite_interval(c["mr_star"][0][0], c["mr_star"][0][1], f"{tid}.mr0_cpp")
        mr1_lo_c, _mr1_hi_c = validate_finite_interval(c["mr_star"][1][0], c["mr_star"][1][1], f"{tid}.mr1_cpp")
        mr_ov = (
            mr0_lo_c > 0.0 and mr1_lo_c > 0.0
            and intervals_overlap(c["mr_star"][0][0], c["mr_star"][0][1], a["mr_star"][0][0], a["mr_star"][0][1], f"{tid}.mr0")
            and intervals_overlap(c["mr_star"][1][0], c["mr_star"][1][1], a["mr_star"][1][0], a["mr_star"][1][1], f"{tid}.mr1")
        )
        j_path = cpp_dir / j_files[tid]
        require(j_path.exists() and "J_box" in a and len(a["J_box"]) == 64, f"Missing J_box for {tid}")
        j_cpp = np.loadtxt(j_path)
        require(j_cpp.shape == (64, 2), f"Unexpected C++ J_box shape for {tid}")
        j_arb = a["J_box"]
        j_ov = all(
            intervals_overlap(float(j_cpp[k, 0]), float(j_cpp[k, 1]), j_arb[k][0], j_arb[k][1], f"{tid}.J[{k}]")
            for k in range(64)
        )
        total_j += 64
        if tid in jpre_files:
            jp_path = cpp_dir / jpre_files[tid]
            require(jp_path.exists(), f"Missing C++ pre-closing Jacobian file {jp_path}")
            require("J_pre_uoff" in a and len(a["J_pre_uoff"]) == 64, f"Missing Arb J_pre_uoff for {tid}")
            jp_cpp = np.loadtxt(jp_path)
            require(jp_cpp.shape == (64, 2), f"Unexpected C++ J_pre_uoff shape for {tid}")
            jp_arb = a["J_pre_uoff"]
            jpre_ov = all(
                intervals_overlap(float(jp_cpp[k, 0]), float(jp_cpp[k, 1]), jp_arb[k][0], jp_arb[k][1], f"{tid}.Jpre[{k}]")
                for k in range(64)
            )
            total_jpre += 64
        else:
            jpre_ov = None
        jpre_s = "N/A" if jpre_ov is None else str(jpre_ov)
        print(
            f"  {tid:<5s}: T_ov={t_ov} | W_ov={w_ov} | P_ov={p_ov} | mr_ov={mr_ov} | J64_ov={j_ov} | Jpre64_ov={jpre_s} "
            f"| C++ T=[{fmt_floor(c['T_lo'], 6)},{fmt_ceil(c['T_hi'], 6)}] vs Arb T=[{fmt_floor(a['T_lo'], 6)},{fmt_ceil(a['T_hi'], 6)}]"
        )
        require(
            t_ov and w_ov and p_ov and mr_ov and j_ov and (jpre_ov is None or jpre_ov),
            f"C++17 vs Arb overlap failed for {tid}",
        )
    require(total_j == 448 and total_jpre == 256, f"Incomplete matrix overlap count: {total_j}/448, {total_jpre}/256")
    print(f">>> CROSS-VERIFIER OVERLAP (7/7 THEOREMS, {total_j}/448 RETURN + {total_jpre}/256 PRE-CLOSING ENTRIES): 100% PASS <<<")


def validate_cert_theorem_ids(cert_obj, expected_tids=None):
    theorems = cert_obj.get("theorems")
    require(isinstance(theorems, list) and len(theorems) > 0, "Certificate 'theorems' must be a non-empty list")
    th_by_id = {}
    for idx, th in enumerate(theorems):
        require(isinstance(th, dict), f"Certificate theorems[{idx}] must be an object")
        tid = th.get("id")
        require(isinstance(tid, str) and len(tid) > 0 and "\x00" not in tid, f"Certificate theorems[{idx}].id must be a non-empty NUL-free string")
        require(tid != "_meta", "Certificate theorem id '_meta' is reserved")
        for fkey in ("j_file", "j_pre_file"):
            if fkey in th:
                fv = th.get(fkey)
                require(isinstance(fv, str) and len(fv) > 0 and "\x00" not in fv, f"Certificate theorems[{idx}].{fkey} invalid or contains NUL")
        require(tid not in th_by_id, f"Duplicate certificate theorem id: {tid!r}")
        c_vec = th.get("center")
        r_vec = th.get("rad")
        require(isinstance(c_vec, list) and isinstance(r_vec, list) and len(c_vec) == len(r_vec) and len(c_vec) in (4, 8),
                f"Certificate {tid}: center/rad must be matching length-4 or length-8 JSON arrays")
        for v_i, cv in enumerate(c_vec):
            parse_strict_number(cv, f"Certificate {tid}.center[{v_i}]")
        for v_i, rv in enumerate(r_vec):
            parse_strict_number(rv, f"Certificate {tid}.rad[{v_i}]", require_positive=True)
        th_by_id[tid] = th
    if expected_tids is not None:
        require(len(theorems) == len(expected_tids) and set(th_by_id.keys()) == set(expected_tids),
                f"Certificate theorem-ID set/cardinality mismatch: {len(theorems)} entries, ids={sorted(th_by_id.keys())}")
    return th_by_id


def load_cert_theorems_arb(cert_path):
    cert = read_json_strict(cert_path)
    validate_cert_theorem_ids(cert)
    par = make_params_from_cert(cert["parameters"])
    return cert, par


def main():
    ap = argparse.ArgumentParser(description="Independent Arb + mpmath.iv verifier for 9-state refrigeration certificates.")
    ap.add_argument("--cert", required=True, help="Path to krawczyk_certificates.json")
    ap.add_argument("--cpp-dir", required=True, help="Directory containing C++17 Jacobian files and cpp_summary.json")
    ap.add_argument("--mode", choices=("all", "ode", "spectrum", "cones"), default="all")
    ap.add_argument("--out-json", default=None, help="Optional path to write structured JSON verification summary")
    args = ap.parse_args()

    _sync_mp_prec()
    cpp_dir = pathlib.Path(args.cpp_dir)
    flint_ctx.prec = 128
    cert, par = load_cert_theorems_arb(args.cert)
    out = {}
    ode_res = {}

    if args.mode in ("all", "ode"):
        # Fail-closed upfront check that all required Verifier A artifacts exist before ODE integration
        require((cpp_dir / "cpp_summary.json").exists(), f"Missing C++17 summary file: {cpp_dir / 'cpp_summary.json'}")
        for req_f in (
            "J_t1a_3lvl.txt", "J_t1b_2lvl.txt", "J_t2_anti.txt",
            "J_t3a_sync_3lvl.txt", "J_t3b_sync_danfoss.txt", "J_t3c_sync_db20.txt", "J_t3c_sync_db22.txt",
            "J_pre_uoff_t3a.txt", "J_pre_uoff_t3b.txt", "J_pre_uoff_t3c1.txt", "J_pre_uoff_t3c2.txt",
        ):
            require((cpp_dir / req_f).exists(), f"Missing required C++17 Jacobian file: {cpp_dir / req_f}")
        for th in cert["theorems"]:
            tid = th["id"]
            title = th["title"]
            law_cfg_q = validate_law_cfg_exact(th["law"], f"{tid}.law")
            arcs_exact = parse_theorem_arcs_exact(th)
            if th["kind"] == "orbit_8d":
                swap_end = th["swap_at_end"]
                require(type(swap_end) is bool, f"{tid}: swap_at_end must be bool")
                pm = th["period_mult"]
                require(type(pm) is int, f"{tid}: period_mult must be exact int")
                if tid == "T2":
                    require(swap_end is True, "T2 must have swap_at_end=true")
                elif tid in ("T1A", "T1B"):
                    require(swap_end is False, f"{tid} must have swap_at_end=false")
                spec_mode = "saddle" if swap_end else "pf"
                ode_res[tid] = verify_orbit_arb(
                    tid, title, th["center"], th["rad"], arcs_exact, law_cfg_q,
                    h_step=0.25, swap_end=swap_end, period_mult=pm,
                    spec_mode=spec_mode, polish_iters=0, par=par,
                )
            elif th["kind"] == "sync_4d":
                c_init_q = parse_rat_exact(th["c_init"], f"{tid}.c_init")
                ode_res[tid] = verify_sync_bouligand_arb(
                    tid, title, th["center"], th["rad"], arcs_exact, law_cfg_q,
                    c_init_q=c_init_q, h_step=0.25, polish_iters=0, par=par,
                )
            else:
                raise VerificationError(f"Unknown certificate kind: {th['kind']!r}")

        # Unconditional fail-closed cross-check against C++17 summary and 448+256 Jacobian files
        cross_check_cpp_vs_arb(cpp_dir, ode_res, cert_obj=cert, cert_path=args.cert)

        arb_spec_res = {}
        arb_spec_res["T1A"] = certify_spectrum_dual(
            "T1A", "ARB-ODE T1A -- 3-LEVEL [1.30,1.50,1.70] ASYMMETRIC ATTRACTOR",
            square=False, mode="pf", j_arb_override=ode_res["T1A"]["_J_arb"],
        )
        arb_spec_res["T1B"] = certify_spectrum_dual(
            "T1B", "ARB-ODE T1B -- 2-LEVEL [1.30,1.70] ASYMMETRIC ATTRACTOR",
            square=False, mode="pf", j_arb_override=ode_res["T1B"]["_J_arb"],
        )
        arb_spec_res["T2"] = certify_spectrum_dual(
            "T2", "ARB-ODE T2 -- ANTI-PHASE SADDLE (FULL PERIOD H^2)",
            square=True, mode="saddle", j_arb_override=ode_res["T2"]["_J_arb"],
        )
        for tid, label in (
            ("T3A", "ARB-ODE T3A -- 3-LEVEL [1.30,1.50,1.70] SYNC INSTABILITY"),
            ("T3B", "ARB-ODE T3B -- 3-LEVEL [1.25,1.35,1.45] SYNC INSTABILITY"),
            ("T3C-1", "ARB-ODE T3C-1 -- 2-LEVEL DB=0.20 [1.30,1.70] SYNC INSTABILITY"),
        ):
            arb_spec_res[tid] = certify_spectrum_dual(
                tid, label, square=False, mode="bouligand_unstable",
                j_arb_override=ode_res[tid]["_J_arb"], pre_uoff_arb_override=ode_res[tid]["_Jpre_arb"],
            )
        out["spectrum_arb_ode"] = arb_spec_res
        out["ode_arb"] = {
            k: {kk: vv for kk, vv in v.items() if not kk.startswith("_")}
            for k, v in ode_res.items()
        }

    if args.mode in ("all", "spectrum"):
        spec_res = {}
        spec_res["T1A"] = certify_spectrum_dual(
            "T1A", "THEOREM T1A -- 3-LEVEL [1.30,1.50,1.70] ASYMMETRIC ATTRACTOR", cpp_dir / "J_t1a_3lvl.txt", square=False, mode="pf"
        )
        spec_res["T1B"] = certify_spectrum_dual(
            "T1B", "THEOREM T1B -- 2-LEVEL [1.30,1.70] ASYMMETRIC ATTRACTOR", cpp_dir / "J_t1b_2lvl.txt", square=False, mode="pf"
        )
        spec_res["T2"] = certify_spectrum_dual(
            "T2", "THEOREM T2 -- ANTI-PHASE SADDLE (FULL PERIOD H^2, ZERO COMP SWITCHES)", cpp_dir / "J_t2_anti.txt", square=True, mode="saddle"
        )
        spec_res["T3A"] = certify_spectrum_dual(
            "T3A", "THEOREM T3A -- 3-LEVEL [1.30,1.50,1.70] SYNC INSTABILITY", cpp_dir / "J_t3a_sync_3lvl.txt", square=False, mode="bouligand_unstable", pre_uoff_path=cpp_dir / "J_pre_uoff_t3a.txt"
        )
        spec_res["T3B"] = certify_spectrum_dual(
            "T3B", "THEOREM T3B -- 3-LEVEL [1.25,1.35,1.45] DAY SYNC INSTABILITY", cpp_dir / "J_t3b_sync_danfoss.txt", square=False, mode="bouligand_unstable", pre_uoff_path=cpp_dir / "J_pre_uoff_t3b.txt"
        )
        spec_res["T3C-1"] = certify_spectrum_dual(
            "T3C-1", "THEOREM T3C-1 -- 2-LEVEL DB=0.20 [1.30,1.70] SYNC INSTABILITY", cpp_dir / "J_t3c_sync_db20.txt", square=False, mode="bouligand_unstable", pre_uoff_path=cpp_dir / "J_pre_uoff_t3c1.txt"
        )
        out["spectrum_dual"] = spec_res

    if args.mode in ("all", "cones"):
        j_db22 = cpp_dir / "J_t3c_sync_db22.txt"
        if args.mode == "all":
            require(j_db22.exists(), f"Missing C++17 T3C-2 Jacobian file: {j_db22}")
        out["t3c2_all4_cones"] = certify_t3c2_all4_cones(
            cert_path=args.cert,
            cpp_j_path=j_db22 if j_db22.exists() else None,
        )

    out["native_arb_to_mp_iv_transfers"] = ARB_TO_MP_IV_TRANSFERS
    print(f"\n>>> NATIVE RUNTIME arb_to_mp_iv EXACT-FRACTION TRANSFERS VERIFIED: {ARB_TO_MP_IV_TRANSFERS} <<<")
    if args.out_json is not None:
        pathlib.Path(args.out_json).write_text(json.dumps(out, indent=2) + "\n")

    if args.mode == "all":
        print("\n=== ALL INDEPENDENT ARB + DUAL-BACKEND SPECTRAL + 4-CONE LYAPUNOV CHECKS PASSED! ===")
    elif args.mode == "ode":
        print("\n=== SCOPED RUN (--mode ode): 7 FIXED-CENTER ARB ODE + CROSS-OVERLAP + ARB-ODE SPECTRA PASSED ===")
    elif args.mode == "spectrum":
        print("\n=== SCOPED RUN (--mode spectrum): DUAL-BACKEND SPECTRA ON C++17 MATRICES PASSED ===")
    elif args.mode == "cones":
        print("\n=== SCOPED RUN (--mode cones): T3C-2 4-CONE COMMON-LYAPUNOV CHECK PASSED ===")


if __name__ == "__main__":
    main()
