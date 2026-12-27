#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""
Numerical Comparison of Sampled PI+Deadband Rack Control vs. Autonomous
Continuous-Time Hysteresis Rack Control on the 9-State ECC 2007 Day Plant.

Compares three distinct control timing architectures using RK4 numerical
integration (default max step dt_max = 0.25 s):
  1. Positive controls: autonomous continuous-time multi-level hysteresis rack
     laws (Theorems T3A, T3B, T3C-1) with 44-iteration bisection event-location
     brackets (< 1e-11 s bracket width).
  2. Continuous-valve, sampled-rack modification of the ECC 2007 PI+deadband
     rack controller (K_p = -75, tau_I = 50 s, DB = 0.20 bar, P_ref = 1.50 bar)
     across both deadband placements (I-only and P+I), sampling periods
     T_s in {1, 10, 60} s, and both small (1e-4 deg C) and large (0.50 deg C)
     initial air-temperature offsets over 36,000 s (10 h; final 5 h reported).
  3. Two-clock ECC 2007 benchmark timing (1 s discrete valve-control clock +
     60 s rack-control clock) across both deadband placements, demonstrating
     that 1 s valve polling reverses the qualitative synchronization behavior
     at T_s = 60 s relative to continuous valve event location.
  4. RK4 step-refinement convergence check (dt_max in {0.25, 0.125, 0.03125} s).

Reports BOTH rack-level state changes per hour and individual equal-capacity
compressor transitions per hour (2 * |c_new - c_old|) as compressor switching
diagnostics derived from the ECC 2007 benchmark counting convention (noting
that ECC 2007 Sec. 5.3.2 Eq. (20) additionally weights valve actuations by 1/100).

Zero AST assert statements. Zero broad except Exception clauses.
"""
import argparse
import json
import pathlib
import numpy as np


class SimulationError(RuntimeError):
    """Raised when any numerical control comparison check fails."""


def require(cond, msg):
    if not cond:
        raise SimulationError(msg)


M_goods, Cp_goods, UA_ga = 200.0, 1000.0, 300.0
M_wall, Cp_wall, UA_aw = 260.0, 385.0, 500.0
M_air, Cp_air = 50.0, 1000.0
UA_wr_max, M_ref_max, tau_fill = 4000.0, 1.0, 40.0
V_suc, V_sl, eta_vol = 5.0, 0.08, 0.81
Q_airload, m_ref_const = 3000.0, 0.20


def f_pow(P):
    return (0.0265 * P**3 - 0.4346 * P**2 + 2.4923 * P + 1.2189) * 1e5


def rhs(x, u0, u1, comp):
    P = x[0]
    Te = -4.3544 * P**2 + 29.2240 * P - 51.2005
    dh = (0.0217 * P**2 - 0.1704 * P + 2.2988) * 1e5
    rho = 4.6073 * P + 0.3798
    dr = -0.0329 * P**3 + 0.2161 * P**2 - 0.4742 * P + 5.4817
    dx = np.zeros(9)
    m_in = 0.0
    for c_idx, u in enumerate((u0, u1)):
        b = 1 + 4 * c_idx
        Tg, Tw, Ta, mr = x[b], x[b + 1], x[b + 2], x[b + 3]
        Qga = UA_ga * (Tg - Ta)
        Qaw = UA_aw * (Ta - Tw)
        Qe = (UA_wr_max / M_ref_max) * mr * (Tw - Te)
        mi = Qe / dh
        m_in += mi
        dx[b] = -Qga / (M_goods * Cp_goods)
        dx[b + 1] = (Qaw - Qe) / (M_wall * Cp_wall)
        dx[b + 2] = (Qga + Q_airload - Qaw) / (M_air * Cp_air)
        dx[b + 3] = (M_ref_max - mr) / tau_fill if u == 1 else -mi
    dx[0] = (m_in + m_ref_const - comp * eta_vol * V_sl * rho) / (V_suc * dr)
    return dx


def rk4(x, dt, u0, u1, comp):
    k1 = rhs(x, u0, u1, comp)
    k2 = rhs(x + 0.5 * dt * k1, u0, u1, comp)
    k3 = rhs(x + 0.5 * dt * k2, u0, u1, comp)
    k4 = rhs(x + dt * k3, u0, u1, comp)
    return x + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)


def active_guards(u0, u1, comp, comp_law):
    gs = [
        ("u0_off", 3, 2.0, -1) if u0 == 1 else ("u0_on", 3, 5.0, +1),
        ("u1_off", 7, 2.0, -1) if u1 == 1 else ("u1_on", 7, 5.0, +1),
    ]
    if comp_law is not None:
        ltype, plow, pmid, phigh = comp_law
        if ltype == "2lvl":
            if comp == 0.5:
                gs.append(("c_100", 0, phigh, +1))
            elif comp == 1.0:
                gs.append(("c_50", 0, plow, -1))
        elif ltype == "3lvl":
            if comp == 0.5:
                gs.append(("c_100", 0, phigh, +1))
                gs.append(("c_0", 0, plow, -1))
            elif comp == 1.0:
                gs.append(("c_50_dn", 0, pmid, -1))
            elif comp == 0.0:
                gs.append(("c_50_up", 0, pmid, +1))
    return gs


def guard_val(x, idx, thr, direction):
    return (x[idx] - thr) * direction


def bisect_event(x, dt, u0, u1, comp, idx, thr, direction):
    lo = 0.0
    hi = dt
    for _ in range(44):
        mid = 0.5 * (lo + hi)
        xm = rk4(x, mid, u0, u1, comp)
        if guard_val(xm, idx, thr, direction) >= 0.0:
            hi = mid
        else:
            lo = mid
    return hi


def apply_event(name, u, comp):
    if name == "u0_on":
        u[0] = 1
    elif name == "u0_off":
        u[0] = 0
    elif name == "u1_on":
        u[1] = 1
    elif name == "u1_off":
        u[1] = 0
    elif name == "c_100":
        comp = 1.0
    elif name in ("c_50", "c_50_dn", "c_50_up"):
        comp = 0.5
    elif name == "c_0":
        comp = 0.0
    return comp


def pi_step_update(P, integ, db_mode, Ts, P_ref=1.50, DB=0.20, Kp=-75.0, tauI=50.0):
    raw_err = P_ref - P
    db_err = 0.0 if abs(raw_err) <= DB else raw_err
    integ = integ + db_err * Ts
    if db_mode == "I-only":
        u_pi = Kp * raw_err + (Kp / tauI) * integ
    elif db_mode == "P+I":
        u_pi = Kp * db_err + (Kp / tauI) * integ
    else:
        raise SimulationError(f"Unknown db_mode: {db_mode}")
    comp = 1.0 if u_pi >= 75.0 else (0.5 if u_pi >= 25.0 else 0.0)
    return comp, integ


def simulate_continuous_valves(
    mode_kind, db_mode=None, Ts=None, comp_law=None, sh=1e-4, horizon_s=36000.0, dt_max=0.25, stop_first_event=False
):
    x = np.array([1.40, 2.5, 0.0, 4.0, 0.1, 2.5, 0.0, 4.0 + sh, 0.1], dtype=float)
    u = [0, 0]
    comp = 0.5
    integ = 0.0

    t = 0.0
    half = 0.5 * horizon_s
    next_pi = 0.0 if mode_kind == "pi" else 1e30
    next_stat = 1.0

    max_dTa = 0.0
    sum_dTa_t = 0.0
    stat_dur = 0.0
    pmin = 1e9
    pmax = -1e9
    rack_sw = 0
    comp_tr = 0
    energy_J = 0.0

    while t < horizon_s - 1e-12:
        if mode_kind == "pi" and abs(t - next_pi) <= 1e-12:
            prev_c = comp
            comp, integ = pi_step_update(float(x[0]), integ, db_mode, Ts)
            if t >= half - 1e-12 and comp != prev_c:
                rack_sw += 1
                comp_tr += int(round(2.0 * abs(comp - prev_c)))
            next_pi += Ts

        gs = active_guards(u[0], u[1], comp, comp_law if mode_kind == "hyst" else None)
        fired_now = False
        for g in gs:
            ev_name, idx, thr, direction = g
            if guard_val(x, idx, thr, direction) >= 0.0:
                if stop_first_event:
                    return {"first_event_t": float(t), "first_event_name": ev_name}
                prev_c = comp
                comp = apply_event(ev_name, u, comp)
                if t >= half - 1e-12 and comp != prev_c:
                    rack_sw += 1
                    comp_tr += int(round(2.0 * abs(comp - prev_c)))
                fired_now = True
                break
        if fired_now:
            continue

        t_target = min(horizon_s, t + dt_max, next_pi, next_stat)
        dt = t_target - t
        if dt <= 1e-14:
            if abs(t_target - next_stat) <= 1e-12:
                next_stat += 1.0
            continue

        xn = rk4(x, dt, u[0], u[1], comp)
        earliest = None
        for g in gs:
            ev_name, idx, thr, direction = g
            if guard_val(xn, idx, thr, direction) >= 0.0:
                dt_ev = bisect_event(x, dt, u[0], u[1], comp, idx, thr, direction)
                if earliest is None or dt_ev < earliest[0]:
                    earliest = (dt_ev, g)

        if earliest is not None:
            dt_ev, (ev_name, idx, thr, _) = earliest
            if stop_first_event:
                return {"first_event_t": float(t + dt_ev), "first_event_name": ev_name}
            x_ev = rk4(x, dt_ev, u[0], u[1], comp)
            if t + dt_ev > half:
                t0_s = max(t, half)
                seg = (t + dt_ev) - t0_s
                if seg > 0.0:
                    xm = 0.5 * (x + x_ev)
                    d0 = abs(x[3] - x[7])
                    d1 = abs(x_ev[3] - x_ev[7])
                    max_dTa = max(max_dTa, d0, d1)
                    sum_dTa_t += 0.5 * (d0 + d1) * seg
                    energy_J += comp * eta_vol * V_sl * f_pow(xm[0]) * seg
                    stat_dur += seg
                    pmin = min(pmin, float(x[0]), float(x_ev[0]))
                    pmax = max(pmax, float(x[0]), float(x_ev[0]))
            x = x_ev
            x[idx] = thr
            t += dt_ev
            prev_c = comp
            comp = apply_event(ev_name, u, comp)
            if t >= half - 1e-12 and comp != prev_c:
                rack_sw += 1
                comp_tr += int(round(2.0 * abs(comp - prev_c)))
        else:
            if t + dt > half:
                t0_s = max(t, half)
                seg = (t + dt) - t0_s
                if seg > 0.0:
                    xm = 0.5 * (x + xn)
                    d0 = abs(x[3] - x[7])
                    d1 = abs(xn[3] - xn[7])
                    max_dTa = max(max_dTa, d0, d1)
                    sum_dTa_t += 0.5 * (d0 + d1) * seg
                    energy_J += comp * eta_vol * V_sl * f_pow(xm[0]) * seg
                    stat_dur += seg
                    pmin = min(pmin, float(x[0]), float(xn[0]))
                    pmax = max(pmax, float(x[0]), float(xn[0]))
            x = xn
            t = t_target
            if abs(t - next_stat) <= 1e-12:
                next_stat += 1.0

    hrs = half / 3600.0
    return {
        "max_dTa": float(max_dTa),
        "mean_dTa": float(sum_dTa_t / stat_dur) if stat_dur > 0.0 else 0.0,
        "P_min": float(pmin),
        "P_max": float(pmax),
        "rack_sw_hr": float(rack_sw / hrs),
        "comp_tr_hr": float(comp_tr / hrs),
        "avg_W": float(energy_J / stat_dur) if stat_dur > 0.0 else 0.0,
    }


def simulate_two_clock_ecc2007(db_mode, Ts_rack=60.0, Ts_valve=1.0, sh=1e-4, horizon_s=36000.0, dt_sub=0.25):
    """ECC 2007 two-clock discrete controller: 1 s valve polling + Ts_rack compressor clock."""
    x = np.array([1.40, 2.5, 0.0, 4.0, 0.1, 2.5, 0.0, 4.0 + sh, 0.1], dtype=float)
    u = [0, 0]
    comp = 0.5
    integ = 0.0
    half = 0.5 * horizon_s
    n_ticks = int(round(horizon_s / Ts_valve))
    n_sub = max(1, int(round(Ts_valve / dt_sub)))
    dt = Ts_valve / n_sub
    rack_every = int(round(Ts_rack / Ts_valve))

    max_dTa = 0.0
    sum_dTa_t = 0.0
    stat_dur = 0.0
    pmin = 1e9
    pmax = -1e9
    rack_sw = 0
    comp_tr = 0
    energy_J = 0.0

    for tick in range(n_ticks):
        t_tick = tick * Ts_valve
        if tick % rack_every == 0:
            prev_c = comp
            comp, integ = pi_step_update(float(x[0]), integ, db_mode, Ts_rack)
            if t_tick >= half - 1e-12 and comp != prev_c:
                rack_sw += 1
                comp_tr += int(round(2.0 * abs(comp - prev_c)))
        if x[3] >= 5.0:
            u[0] = 1
        elif x[3] <= 2.0:
            u[0] = 0
        if x[7] >= 5.0:
            u[1] = 1
        elif x[7] <= 2.0:
            u[1] = 0

        for s in range(n_sub):
            t0 = t_tick + s * dt
            xn = rk4(x, dt, u[0], u[1], comp)
            if t0 + dt > half:
                xm = 0.5 * (x + xn)
                d0 = abs(x[3] - x[7])
                d1 = abs(xn[3] - xn[7])
                max_dTa = max(max_dTa, d0, d1)
                sum_dTa_t += 0.5 * (d0 + d1) * dt
                energy_J += comp * eta_vol * V_sl * f_pow(xm[0]) * dt
                stat_dur += dt
                pmin = min(pmin, float(x[0]), float(xn[0]))
                pmax = max(pmax, float(x[0]), float(xn[0]))
            x = xn

    hrs = half / 3600.0
    return {
        "max_dTa": float(max_dTa),
        "mean_dTa": float(sum_dTa_t / stat_dur) if stat_dur > 0.0 else 0.0,
        "P_min": float(pmin),
        "P_max": float(pmax),
        "rack_sw_hr": float(rack_sw / hrs),
        "comp_tr_hr": float(comp_tr / hrs),
        "avg_W": float(energy_J / stat_dur) if stat_dur > 0.0 else 0.0,
    }


def run_pi_case(db_mode, Ts, sh, horizon_s=36000.0, dt_max=0.25):
    return simulate_continuous_valves("pi", db_mode=db_mode, Ts=Ts, sh=sh, horizon_s=horizon_s, dt_max=dt_max)


def run_hyst_case(comp_law, sh=1e-4, horizon_s=36000.0, dt_max=0.25):
    return simulate_continuous_valves("hyst", comp_law=comp_law, sh=sh, horizon_s=horizon_s, dt_max=dt_max)


def main():
    ap = argparse.ArgumentParser(description="Numerical comparison of sampled PI+deadband vs. autonomous hysteresis.")
    ap.add_argument("--out-json", default=None, help="Optional JSON output path")
    args = ap.parse_args()

    out = {
        "hysteresis_controls": {},
        "pi_continuous_valve": [],
        "pi_two_clock_ecc2007": [],
        "step_refinement": {},
    }

    print("=== POSITIVE CONTROLS: CONTINUOUS-EVENT HYSTERESIS (T3A, T3B, T3C-1) ===")
    for nm, law in [
        ("T3A_3lvl_130_150_170", ("3lvl", 1.30, 1.50, 1.70)),
        ("T3B_3lvl_125_135_145", ("3lvl", 1.25, 1.35, 1.45)),
        ("T3C1_2lvl_130_170", ("2lvl", 1.30, 1.50, 1.70)),
    ]:
        res = run_hyst_case(law, sh=1e-4)
        out["hysteresis_controls"][nm] = res
        print(
            f"  {nm:<24s} sh=1e-4: max|dTa|={res['max_dTa']:.5f} mean|dTa|={res['mean_dTa']:.5f} "
            f"P=[{res['P_min']:.4f},{res['P_max']:.4f}] rack={res['rack_sw_hr']:.1f}/h comp={res['comp_tr_hr']:.1f}/h avgW={res['avg_W']:.1f}W"
        )
        require(res["max_dTa"] > 1.0, f"Positive control {nm} failed to diverge: {res['max_dTa']}")

    print("\n=== MODIFIED CONTINUOUS-VALVE, SAMPLED-RACK PI+DEADBAND (10h, final 5h) ===")
    pi_specs = [
        ("I-only", 1.0, 1e-4, "sync"),
        ("I-only", 10.0, 1e-4, "sync"),
        ("I-only", 60.0, 1e-4, "diverge"),
        ("P+I", 1.0, 1e-4, "sync"),
        ("P+I", 10.0, 1e-4, "sync"),
        ("P+I", 60.0, 1e-4, "diverge"),
        ("I-only", 1.0, 0.50, "sync"),
        ("I-only", 60.0, 0.50, "diverge"),
        ("P+I", 1.0, 0.50, "sync"),
        ("P+I", 60.0, 0.50, "diverge"),
    ]
    for db_mode, Ts, sh, expected in pi_specs:
        res = run_pi_case(db_mode, Ts, sh)
        row = {"db_mode": db_mode, "Ts": Ts, "sh": sh, "expected": expected, **res}
        out["pi_continuous_valve"].append(row)
        print(
            f"  DB={db_mode:<6s} Ts={Ts:4.0f}s sh={sh:<6g}: max|dTa|={res['max_dTa']:.5f} "
            f"mean|dTa|={res['mean_dTa']:.5f} P=[{res['P_min']:.4f},{res['P_max']:.4f}] "
            f"rack={res['rack_sw_hr']:.1f}/h comp={res['comp_tr_hr']:.1f}/h avgW={res['avg_W']:.1f}W"
        )
        if expected == "sync":
            require(res["max_dTa"] < 1e-6, f"Expected 10h synchronization for {db_mode} Ts={Ts}s sh={sh}, got {res['max_dTa']}")
        elif expected == "diverge":
            require(res["max_dTa"] > 1.0, f"Expected divergence for {db_mode} Ts={Ts}s sh={sh}, got {res['max_dTa']}")

    print("\n=== TWO-CLOCK ECC 2007 BENCHMARK TIMING (1s VALVE CLOCK + 60s RACK CLOCK, 10h) ===")
    for db_mode in ("I-only", "P+I"):
        for sh in (1e-4, 0.50):
            res = simulate_two_clock_ecc2007(db_mode, Ts_rack=60.0, Ts_valve=1.0, sh=sh)
            regime = "sync" if res["max_dTa"] < 1e-6 else "diverge"
            row = {"db_mode": db_mode, "Ts_rack": 60.0, "Ts_valve": 1.0, "sh": sh, "regime": regime, **res}
            out["pi_two_clock_ecc2007"].append(row)
            print(
                f"  TwoClock DB={db_mode:<6s} Ts_v=1s Ts_r=60s sh={sh:<6g}: max|dTa|={res['max_dTa']:.5e} "
                f"P=[{res['P_min']:.4f},{res['P_max']:.4f}] rack={res['rack_sw_hr']:.1f}/h comp={res['comp_tr_hr']:.1f}/h "
                f"avgW={res['avg_W']:.1f}W ({regime})"
            )
            if sh < 1e-2:
                require(res["max_dTa"] < 1e-6, f"Expected two-clock 1s-valve sync for {db_mode}, got {res['max_dTa']}")
            else:
                require(res["max_dTa"] > 1.0, f"Expected two-clock large-offset divergence for {db_mode} sh={sh}, got {res['max_dTa']}")

    print("\n=== RK4 STEP-REFINEMENT CONVERGENCE CHECK (I-only, Ts=60s, sh=1e-4) ===")
    ev_times = {}
    for dt_m in (0.25, 0.125, 0.03125):
        r_ev = simulate_continuous_valves("pi", db_mode="I-only", Ts=60.0, sh=1e-4, dt_max=dt_m, stop_first_event=True)
        ev_times[str(dt_m)] = r_ev["first_event_t"]
        print(f"  dt_max={dt_m:<8g}s -> first event ({r_ev['first_event_name']}) at t = {r_ev['first_event_t']:.14f} s")
    diff_coarse = abs(ev_times["0.25"] - ev_times["0.125"])
    diff_fine = abs(ev_times["0.125"] - ev_times["0.03125"])
    print(f"  First-event refinement diffs: |dt0.25-dt0.125|={diff_coarse:.3e} s, |dt0.125-dt0.03125|={diff_fine:.3e} s")
    require(
        diff_coarse < 1e-7 and diff_fine < 1e-8 and diff_fine < diff_coarse,
        f"First-event refinement convergence check failed: coarse={diff_coarse:.3e}, fine={diff_fine:.3e}",
    )
    r_half = run_pi_case("I-only", 60.0, 1e-4, dt_max=0.125)
    print(
        f"  10h full run at dt_max=0.125s: max|dTa|={r_half['max_dTa']:.5f} (confirms qualitative divergence > 1 deg C)"
    )
    require(r_half["max_dTa"] > 1.0, f"Step-refined 60s run failed to diverge: {r_half['max_dTa']}")
    out["step_refinement"] = {
        "first_event_times": ev_times,
        "full_10h_dt_0_125": r_half,
    }

    if args.out_json is not None:
        pathlib.Path(args.out_json).write_text(json.dumps(out, indent=2) + "\n")

    print(">>> ALL PI+DEADBAND, TWO-CLOCK, HYSTERESIS & STEP-REFINEMENT CONTROLS: PASS <<<")


if __name__ == "__main__":
    main()
