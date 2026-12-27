// Copyright (c) 2026 Anders Houlberg. All rights reserved.
// Released under MIT license as described in the file LICENSE.
//
// Zero-dependency C++17 outward-rounded interval Picard-Taylor validated-ODE
// and hybrid-itinerary Krawczyk certifier for the 9-state nonlinear ECC 2007
// supermarket refrigeration benchmark under autonomous multi-level hysteresis
// rack control (Theorems T1A, T1B, T2, T3A, T3B, T3C-1, T3C-2).

#include <cfenv>
#include <cstring>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <array>
#include <vector>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <cctype>
#include <cstdlib>
#include <algorithm>
#include <limits>
#include <string>
#include <cerrno>
#include <climits>

#pragma clang fp contract(off)

struct Rat {
    int64_t num, den;
    Rat() : num(0), den(1) {}
    Rat(int64_t n, int64_t d) : num(n), den(d) {}
};
inline bool rat_eq(const Rat& a, const Rat& b) {
    return a.den > 0 && b.den > 0 && (static_cast<__int128>(a.num) * b.den == static_cast<__int128>(b.num) * a.den);
}
inline bool rat_lt(const Rat& a, const Rat& b) {
    return a.den > 0 && b.den > 0 && (static_cast<__int128>(a.num) * b.den < static_cast<__int128>(b.num) * a.den);
}
inline bool is_admissible_comp_rat(const Rat& r) {
    return rat_eq(r, Rat(0, 1)) || rat_eq(r, Rat(1, 2)) || rat_eq(r, Rat(1, 1));
}
inline double rat_to_comp_double(const Rat& r) {
    if (rat_eq(r, Rat(0, 1))) return 0.0;
    if (rat_eq(r, Rat(1, 2))) return 0.5;
    return 1.0;
}

struct Iv {
    double lo, hi;
    Iv() : lo(0.0), hi(0.0) {}
    Iv(double v) : lo(v), hi(v) {}
    Iv(double l, double h) : lo(l), hi(h) {}
    static inline double dn(double x) { return std::nextafter(x, -std::numeric_limits<double>::infinity()); }
    static inline double up(double x) { return std::nextafter(x,  std::numeric_limits<double>::infinity()); }
    static inline Iv rat(int64_t num, int64_t den) {
        if (den <= 0) return Iv(-std::numeric_limits<double>::infinity(), std::numeric_limits<double>::infinity());
        constexpr int64_t EXACT_LIM = (1LL << 53);
        int64_t anum = (num == INT64_MIN) ? INT64_MAX : std::llabs(num);
        if (anum <= EXACT_LIM && den <= EXACT_LIM) {
            double q = double(num) / double(den);
            if (num % den == 0) return Iv(q, q);
            return Iv(dn(q), up(q));
        }
        double nd = double(num), dd = double(den);
        Iv ni(dn(nd), up(nd));
        Iv di(dn(dd), up(dd));
        if (di.lo <= 0.0) return Iv(-std::numeric_limits<double>::infinity(), std::numeric_limits<double>::infinity());
        Iv inv(dn(1.0 / di.hi), up(1.0 / di.lo));
        double p1 = ni.lo * inv.lo, p2 = ni.lo * inv.hi, p3 = ni.hi * inv.lo, p4 = ni.hi * inv.hi;
        return Iv(dn(std::min({p1, p2, p3, p4})), up(std::max({p1, p2, p3, p4})));
    }
    static inline Iv exp_iv(const Iv& x);
    double mid() const { return 0.5 * (lo + hi); }
    double rad() const { return up(std::max(hi - mid(), mid() - lo)); }
    double mag() const { return std::max(std::abs(lo), std::abs(hi)); }
    bool contains_zero() const { return lo <= 0.0 && hi >= 0.0; }
    bool finite() const { return std::isfinite(lo) && std::isfinite(hi) && lo <= hi; }
};

inline Iv operator+(const Iv& a, const Iv& b) { return Iv(Iv::dn(a.lo + b.lo), Iv::up(a.hi + b.hi)); }
inline Iv operator-(const Iv& a, const Iv& b) { return Iv(Iv::dn(a.lo - b.hi), Iv::up(a.hi - b.lo)); }
inline Iv operator-(const Iv& a) { return Iv(-a.hi, -a.lo); }
inline Iv operator*(const Iv& a, const Iv& b) {
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    return Iv(Iv::dn(std::min({p1, p2, p3, p4})), Iv::up(std::max({p1, p2, p3, p4})));
}
inline Iv operator/(const Iv& a, const Iv& b) {
    if (b.lo <= 0.0 && b.hi >= 0.0)
        return Iv(-std::numeric_limits<double>::infinity(), std::numeric_limits<double>::infinity());
    Iv inv(Iv::dn(1.0 / b.hi), Iv::up(1.0 / b.lo));
    return a * inv;
}
inline Iv hull(const Iv& a, const Iv& b) { return Iv(std::min(a.lo, b.lo), std::max(a.hi, b.hi)); }
inline Iv sqr(const Iv& a) {
    if (a.lo >= 0.0) return Iv(Iv::dn(a.lo * a.lo), Iv::up(a.hi * a.hi));
    if (a.hi <= 0.0) return Iv(Iv::dn(a.hi * a.hi), Iv::up(a.lo * a.lo));
    double m = std::max(-a.lo, a.hi);
    return Iv(0.0, Iv::up(m * m));
}
// Rigorous cube(a): outward-rounded in both multiplications.
inline Iv cube(const Iv& a) {
    double l2 = (a.lo >= 0.0) ? Iv::dn(a.lo * a.lo) : Iv::up(a.lo * a.lo);
    double h2 = (a.hi >= 0.0) ? Iv::up(a.hi * a.hi) : Iv::dn(a.hi * a.hi);
    return Iv(Iv::dn(l2 * a.lo), Iv::up(h2 * a.hi));
}

// Proved pure-interval exponential via exact range reduction (x = k*ln(2) + r, |r| <= 0.36)
// and degree-24 Taylor polynomial evaluated exclusively in outward-rounded Iv arithmetic
// with rigorous Lagrange remainder |R_25(r)| <= (0.4^25 / 25!) * exp(0.4) < 1e-34.
// Exact adjacent IEEE-754 binary64 enclosures of ln(2):
//   0x1.62e42fefa39efp-1 < ln(2) < 0x1.62e42fefa39f0p-1.
inline Iv exp_point_iv(double v) {
    if (!std::isfinite(v)) return Iv(-std::numeric_limits<double>::infinity(), std::numeric_limits<double>::infinity());
    if (v > 709.0) return Iv(std::numeric_limits<double>::infinity(), std::numeric_limits<double>::infinity());
    if (v < -745.0) return Iv(0.0, std::numeric_limits<double>::denorm_min());
    const double LN2_LO = 0x1.62e42fefa39efp-1;
    const double LN2_HI = 0x1.62e42fefa39f0p-1;
    const Iv LN2_IV(LN2_LO, LN2_HI);
    int k = int(std::llround(v / 0.6931471805599453));
    Iv r = Iv(v) - Iv(double(k)) * LN2_IV;
    if (!r.finite() || r.mag() > 0.4) {
        return Iv(-std::numeric_limits<double>::infinity(), std::numeric_limits<double>::infinity());
    }
    Iv sum(1.0);
    for (int j = 24; j >= 1; --j) {
        sum = Iv(1.0) + (r / Iv(double(j))) * sum;
    }
    // Rigorous Lagrange remainder: |R_25(r)| <= (0.4^25 / 25!) * 1.5 < 1.1e-35 < 1e-34.
    sum = sum + Iv(-1.0e-34, 1.0e-34);
    double s_lo = std::max(0.0, sum.lo);
    double s_hi = sum.hi;
    double out_lo = std::ldexp(s_lo, k);
    double out_hi = std::ldexp(s_hi, k);
    if (k < -1021) {
        out_lo = std::max(0.0, Iv::dn(out_lo));
        out_hi = Iv::up(out_hi);
    }
    return Iv(std::max(0.0, out_lo), out_hi);
}
inline Iv Iv::exp_iv(const Iv& x) {
    if (!x.finite()) return Iv(-std::numeric_limits<double>::infinity(), std::numeric_limits<double>::infinity());
    Iv e_lo = exp_point_iv(x.lo);
    Iv e_hi = exp_point_iv(x.hi);
    if (!e_lo.finite() || !e_hi.finite()) {
        return Iv(-std::numeric_limits<double>::infinity(), std::numeric_limits<double>::infinity());
    }
    return Iv(std::max(0.0, e_lo.lo), e_hi.hi);
}

// Exact base-10^9 unsigned big integer for mathematically exact binary64-to-decimal
// directed (floor / ceil) formatting with zero floating-point rounding error.
struct BigUInt {
    static constexpr uint32_t BASE = 1000000000u;
    std::vector<uint32_t> limbs; // little-endian
    explicit BigUInt(uint64_t v = 0) {
        while (v > 0) {
            limbs.push_back(static_cast<uint32_t>(v % BASE));
            v /= BASE;
        }
    }
    bool is_zero() const { return limbs.empty(); }
    void trim() {
        while (!limbs.empty() && limbs.back() == 0u) limbs.pop_back();
    }
    void add_u32(uint32_t k) {
        uint64_t carry = k;
        for (size_t i = 0; i < limbs.size() && carry > 0; ++i) {
            uint64_t cur = static_cast<uint64_t>(limbs[i]) + carry;
            limbs[i] = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        while (carry > 0) {
            limbs.push_back(static_cast<uint32_t>(carry % BASE));
            carry /= BASE;
        }
    }
    void mul_u32(uint32_t k) {
        if (is_zero() || k == 1u) return;
        if (k == 0u) { limbs.clear(); return; }
        uint64_t carry = 0;
        for (size_t i = 0; i < limbs.size(); ++i) {
            uint64_t cur = static_cast<uint64_t>(limbs[i]) * k + carry;
            limbs[i] = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        while (carry > 0) {
            limbs.push_back(static_cast<uint32_t>(carry % BASE));
            carry /= BASE;
        }
    }
    uint32_t div_u32(uint32_t k) {
        uint64_t rem = 0;
        for (size_t idx = limbs.size(); idx > 0; --idx) {
            uint64_t cur = rem * BASE + limbs[idx - 1];
            limbs[idx - 1] = static_cast<uint32_t>(cur / k);
            rem = cur % k;
        }
        trim();
        return static_cast<uint32_t>(rem);
    }
    std::string to_dec_str() const {
        if (limbs.empty()) return "0";
        std::string out = std::to_string(limbs.back());
        char buf[16];
        for (size_t idx = limbs.size() - 1; idx > 0; --idx) {
            std::snprintf(buf, sizeof(buf), "%09u", limbs[idx - 1]);
            out.append(buf);
        }
        return out;
    }
};

// Exact integer floor or ceiling of |x| * 10^scale_pow10 for finite x > 0.
static BigUInt exact_scale_pos(double abs_x, int scale_pow10, bool round_up) {
    int e2 = 0;
    double m_d = std::frexp(abs_x, &e2);
    uint64_t mant = static_cast<uint64_t>(std::ldexp(m_d, 53));
    int shift2 = e2 - 53;
    BigUInt num(mant);
    if (scale_pow10 > 0) {
        int p = scale_pow10;
        while (p >= 9) { num.mul_u32(1000000000u); p -= 9; }
        uint32_t mul10 = 1u;
        for (int i = 0; i < p; ++i) mul10 *= 10u;
        if (mul10 > 1u) num.mul_u32(mul10);
    }
    if (shift2 > 0) {
        int p = shift2;
        while (p >= 30) { num.mul_u32(1u << 30); p -= 30; }
        if (p > 0) num.mul_u32(1u << p);
    }
    bool any_rem = false;
    if (shift2 < 0) {
        int p = -shift2;
        while (p >= 30) {
            if (num.div_u32(1u << 30) != 0u) any_rem = true;
            p -= 30;
        }
        if (p > 0) {
            if (num.div_u32(1u << p) != 0u) any_rem = true;
        }
    }
    if (scale_pow10 < 0) {
        int p = -scale_pow10;
        while (p >= 9) {
            if (num.div_u32(1000000000u) != 0u) any_rem = true;
            p -= 9;
        }
        uint32_t div10 = 1u;
        for (int i = 0; i < p; ++i) div10 *= 10u;
        if (div10 > 1u && num.div_u32(div10) != 0u) any_rem = true;
    }
    if (round_up && any_rem) num.add_u32(1u);
    return num;
}

static std::string fmt_directed_dec(double x, int digits, bool round_up, bool show_plus = false) {
    if (!std::isfinite(x)) return std::isnan(x) ? "nan" : (x > 0 ? "inf" : "-inf");
    if (digits < 0) digits = 0;
    if (x == 0.0) {
        std::string z = show_plus ? "+0" : "0";
        if (digits > 0) { z.push_back('.'); z.append(size_t(digits), '0'); }
        return z;
    }
    bool neg = (x < 0.0);
    bool mag_up = neg ? (!round_up) : round_up;
    BigUInt q = exact_scale_pos(std::fabs(x), digits, mag_up);
    std::string ds = q.to_dec_str();
    if (static_cast<int>(ds.size()) <= digits) {
        ds = std::string(size_t(digits + 1 - static_cast<int>(ds.size())), '0') + ds;
    }
    std::string body = (digits > 0)
        ? (ds.substr(0, ds.size() - size_t(digits)) + "." + ds.substr(ds.size() - size_t(digits)))
        : ds;
    if (q.is_zero()) return show_plus ? ("+" + body) : body;
    if (neg) return "-" + body;
    return show_plus ? ("+" + body) : body;
}

inline std::string fmt_floor_exact(double x, int digits, bool show_plus = false) {
    return fmt_directed_dec(x, digits, false, show_plus);
}
inline std::string fmt_ceil_exact(double x, int digits, bool show_plus = false) {
    return fmt_directed_dec(x, digits, true, show_plus);
}

static std::string fmt_directed_sci(double x, int frac_digits, bool round_up, bool show_plus = false) {
    if (!std::isfinite(x)) return std::isnan(x) ? "nan" : (x > 0 ? "inf" : "-inf");
    if (frac_digits < 0) frac_digits = 0;
    if (x == 0.0) {
        std::string z = show_plus ? "+0" : "0";
        if (frac_digits > 0) { z.push_back('.'); z.append(size_t(frac_digits), '0'); }
        return z + "e+00";
    }
    bool neg = (x < 0.0);
    bool mag_up = neg ? (!round_up) : round_up;
    double ax = std::fabs(x);
    int e10 = static_cast<int>(std::floor(std::log10(ax)));
    // Exact rational exponent correction: enforce 10^e10 <= ax < 10^(e10+1) before directed scaling
    while (exact_scale_pos(ax, -e10, false).is_zero()) {
        --e10;
    }
    while (!exact_scale_pos(ax, -(e10 + 1), false).is_zero()) {
        ++e10;
    }
    BigUInt q = exact_scale_pos(ax, frac_digits - e10, mag_up);
    std::string ds = q.to_dec_str();
    if (static_cast<int>(ds.size()) > frac_digits + 1) {
        ++e10;
        q = exact_scale_pos(ax, frac_digits - e10, mag_up);
        ds = q.to_dec_str();
    }
    if (static_cast<int>(ds.size()) < frac_digits + 1) {
        ds = std::string(size_t(frac_digits + 1 - static_cast<int>(ds.size())), '0') + ds;
    }
    std::string mant = (frac_digits > 0) ? (ds.substr(0, 1) + "." + ds.substr(1)) : ds;
    char ebuf[16];
    std::snprintf(ebuf, sizeof(ebuf), "e%+03d", e10);
    if (q.is_zero()) return (show_plus ? "+" : "") + mant + "e+00";
    if (neg) return "-" + mant + ebuf;
    return (show_plus ? "+" : "") + mant + ebuf;
}

inline std::string fmt_floor_sci(double x, int frac_digits, bool show_plus = false) {
    return fmt_directed_sci(x, frac_digits, false, show_plus);
}
inline std::string fmt_ceil_sci(double x, int frac_digits, bool show_plus = false) {
    return fmt_directed_sci(x, frac_digits, true, show_plus);
}

// Zero-dependency FIPS 180-4 SHA-256 hex digest for binding cpp_summary.json to exact cert bytes.
static std::string sha256_hex(const std::string& data) {
    static const uint32_t K[64] = {
        0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
        0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
        0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
        0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
        0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
        0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
        0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
        0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
    };
    uint32_t H[8] = {
        0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
        0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u
    };
    auto rotr = [](uint32_t x, uint32_t n) -> uint32_t { return (x >> n) | (x << (32u - n)); };
    std::vector<uint8_t> msg(data.begin(), data.end());
    uint64_t bit_len = static_cast<uint64_t>(msg.size()) * 8ULL;
    msg.push_back(0x80u);
    while ((msg.size() % 64u) != 56u) msg.push_back(0x00u);
    for (int i = 7; i >= 0; --i) msg.push_back(static_cast<uint8_t>((bit_len >> (i * 8)) & 0xffu));
    for (size_t off = 0; off < msg.size(); off += 64u) {
        uint32_t w[64];
        for (int i = 0; i < 16; ++i) {
            w[i] = (static_cast<uint32_t>(msg[off + 4*i]) << 24)
                 | (static_cast<uint32_t>(msg[off + 4*i + 1]) << 16)
                 | (static_cast<uint32_t>(msg[off + 4*i + 2]) << 8)
                 |  static_cast<uint32_t>(msg[off + 4*i + 3]);
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(w[i-15], 7) ^ rotr(w[i-15], 18) ^ (w[i-15] >> 3);
            uint32_t s1 = rotr(w[i-2], 17) ^ rotr(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=H[0], b=H[1], c=H[2], d=H[3], e=H[4], f=H[5], g=H[6], h=H[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = h + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            h = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        H[0]+=a; H[1]+=b; H[2]+=c; H[3]+=d; H[4]+=e; H[5]+=f; H[6]+=g; H[7]+=h;
    }
    char out[65];
    for (int i = 0; i < 8; ++i) std::snprintf(out + 8*i, 9, "%08x", H[i]);
    out[64] = '\0';
    return std::string(out);
}

// Exact rational enclosures of physical plant parameters (loaded from external JSON certificate)
Iv M_goods(200.0), Cp_goods(1000.0), UA_ga(300.0);
Iv M_wall(260.0), Cp_wall(385.0), UA_aw(500.0);
Iv M_air(50.0), Cp_air(1000.0);
Iv UA_wr_max(4000.0), M_ref_max(1.0), tau_fill(40.0);
Iv V_suc(5.0);
Iv V_sl        = Iv::rat(8, 100);
Iv eta_vol     = Iv::rat(81, 100);
Iv Q_airload(3000.0);
Iv m_ref_const = Iv::rat(2, 10);

Iv c_Te2 = Iv::rat(-43544, 10000);
Iv c_Te1 = Iv::rat(292240, 10000);
Iv c_Te0 = Iv::rat(-512005, 10000);

Iv c_dh2 = Iv::rat(2170, 1);
Iv c_dh1 = Iv::rat(-17040, 1);
Iv c_dh0 = Iv::rat(229880, 1);

Iv c_rh1 = Iv::rat(46073, 10000);
Iv c_rh0 = Iv::rat(3798, 10000);

Iv c_dr3 = Iv::rat(-329, 10000);
Iv c_dr2 = Iv::rat(2161, 10000);
Iv c_dr1 = Iv::rat(-4742, 10000);
Iv c_dr0 = Iv::rat(54817, 10000);

Iv c_fp3 = Iv::rat(2650, 1);
Iv c_fp2 = Iv::rat(-43460, 1);
Iv c_fp1 = Iv::rat(249230, 1);
Iv c_fp0 = Iv::rat(121890, 1);

inline Iv eval_power_W(const Iv& P, double comp_d) {
    Iv comp(comp_d);
    Iv fp = c_fp3 * cube(P) + c_fp2 * sqr(P) + c_fp1 * P + c_fp0;
    return comp * eta_vol * V_sl * fp;
}

using Vec9 = std::array<Iv, 9>;

inline Iv eval_Te_iv(const Iv& P) {
    return c_Te2 * sqr(P) + c_Te1 * P + c_Te0;
}
inline Iv eval_dh_iv(const Iv& P) {
    return c_dh2 * sqr(P) + c_dh1 * P + c_dh0;
}
inline void accum_closed_mass_step(const Vec9& Y, int u0, int u1, const Iv& dt_iv,
                                   double min_dT[2], Iv D_acc[2], Iv Ton_acc[2]) {
    Iv P = Y[0];
    Iv Te = eval_Te_iv(P);
    Iv dh = eval_dh_iv(P);
    int us[2] = {u0, u1};
    int widx[2] = {2, 6};
    for (int i = 0; i < 2; ++i) {
        if (us[i] == 0) {
            Iv dT = Y[widx[i]] - Te;
            min_dT[i] = std::min(min_dT[i], dT.lo);
            Iv k_iv = (UA_wr_max * dT) / (M_ref_max * dh);
            D_acc[i] = D_acc[i] + k_iv * dt_iv;
        } else {
            Ton_acc[i] = Ton_acc[i] + dt_iv;
        }
    }
}
inline bool compute_periodic_mass_iv(const Iv& D_iv, const Iv& Ton_iv, Iv& out_mr) {
    if (!D_iv.finite() || !Ton_iv.finite() || D_iv.lo <= 0.0 || Ton_iv.lo <= 0.0) return false;
    if (!M_ref_max.finite() || M_ref_max.lo <= 0.0 || !tau_fill.finite() || tau_fill.lo <= 0.0) return false;
    Iv e_neg = Iv::exp_iv(-(Ton_iv / tau_fill));
    Iv e_pos = Iv::exp_iv(D_iv);
    Iv num = Iv(1.0) - e_neg;
    Iv den = e_pos - e_neg;
    if (!num.finite() || !den.finite() || num.lo <= 0.0 || den.lo <= 0.0) return false;
    out_mr = M_ref_max * (num / den);
    return out_mr.finite() && out_mr.lo > 0.0;
}
using Mat9 = std::array<std::array<Iv, 9>, 9>;

bool eval_f_and_J(const Vec9& x, int u0, int u1, double comp_d, Vec9& f, Mat9& J) {
    Iv comp(comp_d);
    Iv P = x[0], P2 = sqr(P), P3 = cube(P);
    Iv Te  = c_Te2 * P2 + c_Te1 * P + c_Te0;
    Iv dTe = (Iv(2.0) * c_Te2) * P + c_Te1;
    Iv dh  = c_dh2 * P2 + c_dh1 * P + c_dh0;
    Iv ddh = (Iv(2.0) * c_dh2) * P + c_dh1;
    Iv rho = c_rh1 * P + c_rh0;
    Iv drho = c_rh1;
    Iv dr  = c_dr3 * P3 + c_dr2 * P2 + c_dr1 * P + c_dr0;
    Iv ddr = (Iv(3.0) * c_dr3) * P2 + (Iv(2.0) * c_dr2) * P + c_dr1;

    if (dh.contains_zero() || dr.contains_zero()) return false;

    for (int i = 0; i < 9; ++i) for (int j = 0; j < 9; ++j) J[i][j] = Iv(0.0);

    Iv inv_MgCg = Iv(1.0) / (M_goods * Cp_goods);
    Iv inv_MwCw = Iv(1.0) / (M_wall * Cp_wall);
    Iv inv_MaCa = Iv(1.0) / (M_air * Cp_air);
    Iv k_wr = UA_wr_max / M_ref_max;
    Iv inv_dh = Iv(1.0) / dh;
    Iv inv_dh2 = inv_dh * inv_dh;
    Iv inv_denom = Iv(1.0) / (V_suc * dr);

    Iv m_in(0.0), dm_in_dP(0.0);
    int us[2] = {u0, u1};

    for (int c = 0; c < 2; ++c) {
        int b = 1 + 4 * c;
        Iv Tg = x[b], Tw = x[b+1], Ta = x[b+2], mr = x[b+3];
        Iv Qga = UA_ga * (Tg - Ta);
        Iv Qaw = UA_aw * (Ta - Tw);
        Iv dT = Tw - Te;
        Iv Qe = k_wr * mr * dT;
        Iv mi = Qe * inv_dh;

        Iv dQe_dP = -k_wr * mr * dTe;
        Iv dQe_dTw = k_wr * mr;
        Iv dQe_dmr = k_wr * dT;

        Iv dmi_dP = (dQe_dP * dh - Qe * ddh) * inv_dh2;
        Iv dmi_dTw = dQe_dTw * inv_dh;
        Iv dmi_dmr = dQe_dmr * inv_dh;

        m_in = m_in + mi;
        dm_in_dP = dm_in_dP + dmi_dP;

        f[b] = -Qga * inv_MgCg;
        J[b][b]   = -UA_ga * inv_MgCg;
        J[b][b+2] =  UA_ga * inv_MgCg;

        f[b+1] = (Qaw - Qe) * inv_MwCw;
        J[b+1][0]   = -dQe_dP * inv_MwCw;
        J[b+1][b+1] = (-UA_aw - dQe_dTw) * inv_MwCw;
        J[b+1][b+2] =  UA_aw * inv_MwCw;
        J[b+1][b+3] = -dQe_dmr * inv_MwCw;

        f[b+2] = (Qga + Q_airload - Qaw) * inv_MaCa;
        J[b+2][b]   =  UA_ga * inv_MaCa;
        J[b+2][b+1] =  UA_aw * inv_MaCa;
        J[b+2][b+2] = -(UA_ga + UA_aw) * inv_MaCa;

        if (us[c] == 1) {
            f[b+3] = (M_ref_max - mr) / tau_fill;
            J[b+3][b+3] = Iv(-1.0) / tau_fill;
        } else {
            f[b+3] = -mi;
            J[b+3][0]   = -dmi_dP;
            J[b+3][b+1] = -dmi_dTw;
            J[b+3][b+3] = -dmi_dmr;
        }

        J[0][b+1] = dmi_dTw * inv_denom;
        J[0][b+3] = dmi_dmr * inv_denom;
    }

    Iv V_comp = comp * eta_vol * V_sl;
    Iv num = m_in + m_ref_const - V_comp * rho;
    Iv den = V_suc * dr;
    f[0] = num / den;
    Iv dnum_dP = dm_in_dP - V_comp * drho;
    Iv dden_dP = V_suc * ddr;
    J[0][0] = (dnum_dP * den - num * dden_dP) / (den * den);
    for (int i = 0; i < 9; ++i) if (!f[i].finite()) return false;
    return true;
}

constexpr int KMAX = 5;
struct Jet {
    Iv c[KMAX + 1];
    Jet() { for (int i = 0; i <= KMAX; ++i) c[i] = Iv(0.0); }
    Jet(const Iv& v) { c[0] = v; for (int i = 1; i <= KMAX; ++i) c[i] = Iv(0.0); }
};

inline Jet j_add(const Jet& a, const Jet& b, int deg) {
    Jet r; for (int i = 0; i <= deg; ++i) r.c[i] = a.c[i] + b.c[i]; return r;
}
inline Jet j_sub(const Jet& a, const Jet& b, int deg) {
    Jet r; for (int i = 0; i <= deg; ++i) r.c[i] = a.c[i] - b.c[i]; return r;
}
inline Jet j_mul(const Jet& a, const Jet& b, int deg) {
    Jet r;
    for (int k = 0; k <= deg; ++k) {
        Iv s(0.0);
        for (int i = 0; i <= k; ++i) s = s + a.c[i] * b.c[k - i];
        r.c[k] = s;
    }
    return r;
}
inline Jet j_scale(const Jet& a, const Iv& s, int deg) {
    Jet r; for (int i = 0; i <= deg; ++i) r.c[i] = a.c[i] * s; return r;
}
inline Jet j_div(const Jet& a, const Jet& b, int deg) {
    Jet r;
    Iv inv_b0 = Iv(1.0) / b.c[0];
    for (int k = 0; k <= deg; ++k) {
        Iv s = a.c[k];
        for (int i = 1; i <= k; ++i) s = s - b.c[i] * r.c[k - i];
        r.c[k] = s * inv_b0;
    }
    return r;
}

void taylor_ode(const Vec9& x0, int u0, int u1, double comp_d, int deg, std::array<Jet, 9>& x) {
    Iv comp(comp_d);
    for (int i = 0; i < 9; ++i) x[i] = Jet(x0[i]);
    Iv inv_MgCg = Iv(1.0) / (M_goods * Cp_goods);
    Iv inv_MwCw = Iv(1.0) / (M_wall * Cp_wall);
    Iv inv_MaCa = Iv(1.0) / (M_air * Cp_air);
    Iv k_wr = UA_wr_max / M_ref_max;
    Iv V_comp = comp * eta_vol * V_sl;
    int us[2] = {u0, u1};

    for (int k = 0; k < deg; ++k) {
        Jet P = x[0];
        Jet P2 = j_mul(P, P, k);
        Jet P3 = j_mul(P2, P, k);
        Jet Te = j_add(j_add(j_scale(P2, c_Te2, k), j_scale(P, c_Te1, k), k), Jet(c_Te0), k);
        Jet dh = j_add(j_add(j_scale(P2, c_dh2, k), j_scale(P, c_dh1, k), k), Jet(c_dh0), k);
        Jet rho = j_add(j_scale(P, c_rh1, k), Jet(c_rh0), k);
        Jet dr = j_add(j_add(j_scale(P3, c_dr3, k), j_scale(P2, c_dr2, k), k),
                       j_add(j_scale(P, c_dr1, k), Jet(c_dr0), k), k);

        Jet m_in;
        for (int c = 0; c < 2; ++c) {
            int b = 1 + 4 * c;
            Jet Qga = j_scale(j_sub(x[b], x[b+2], k), UA_ga, k);
            Jet Qaw = j_scale(j_sub(x[b+2], x[b+1], k), UA_aw, k);
            Jet Qe = j_scale(j_mul(x[b+3], j_sub(x[b+1], Te, k), k), k_wr, k);
            Jet mi = j_div(Qe, dh, k);
            m_in = j_add(m_in, mi, k);

            Iv fk_g = -Qga.c[k] * inv_MgCg;
            Iv fk_w = (Qaw.c[k] - Qe.c[k]) * inv_MwCw;
            Iv fk_a = (Qga.c[k] + (k == 0 ? Q_airload : Iv(0.0)) - Qaw.c[k]) * inv_MaCa;
            Iv fk_m = (us[c] == 1) ? (((k == 0 ? M_ref_max : Iv(0.0)) - x[b+3].c[k]) / tau_fill) : (-mi.c[k]);

            Iv inv_kp1 = Iv(1.0) / Iv(double(k + 1));
            x[b].c[k+1]   = fk_g * inv_kp1;
            x[b+1].c[k+1] = fk_w * inv_kp1;
            x[b+2].c[k+1] = fk_a * inv_kp1;
            x[b+3].c[k+1] = fk_m * inv_kp1;
        }
        Jet num = j_sub(j_add(m_in, Jet(m_ref_const), k), j_scale(rho, V_comp, k), k);
        Jet den = j_scale(dr, V_suc, k);
        Jet f0 = j_div(num, den, k);
        x[0].c[k+1] = f0.c[k] / Iv(double(k + 1));
    }
}

void taylor_jacobian(const std::array<Jet, 9>& x, int u0, int u1, double comp_d, int deg,
                     std::array<std::array<Jet, 9>, 9>& Jjet) {
    Iv comp(comp_d);
    for (int i = 0; i < 9; ++i) for (int j = 0; j < 9; ++j) Jjet[i][j] = Jet(Iv(0.0));

    Jet P = x[0];
    Jet P2 = j_mul(P, P, deg);
    Jet P3 = j_mul(P2, P, deg);
    Jet Te  = j_add(j_add(j_scale(P2, c_Te2, deg), j_scale(P, c_Te1, deg), deg), Jet(c_Te0), deg);
    Jet dTe = j_add(j_scale(P, Iv(2.0) * c_Te2, deg), Jet(c_Te1), deg);
    Jet dh  = j_add(j_add(j_scale(P2, c_dh2, deg), j_scale(P, c_dh1, deg), deg), Jet(c_dh0), deg);
    Jet ddh = j_add(j_scale(P, Iv(2.0) * c_dh2, deg), Jet(c_dh1), deg);
    Jet rho = j_add(j_scale(P, c_rh1, deg), Jet(c_rh0), deg);
    Jet dr  = j_add(j_add(j_scale(P3, c_dr3, deg), j_scale(P2, c_dr2, deg), deg),
                    j_add(j_scale(P, c_dr1, deg), Jet(c_dr0), deg), deg);
    Jet ddr = j_add(j_add(j_scale(P2, Iv(3.0) * c_dr3, deg), j_scale(P, Iv(2.0) * c_dr2, deg), deg),
                    Jet(c_dr1), deg);

    Iv inv_MgCg = Iv(1.0) / (M_goods * Cp_goods);
    Iv inv_MwCw = Iv(1.0) / (M_wall * Cp_wall);
    Iv inv_MaCa = Iv(1.0) / (M_air * Cp_air);
    Iv k_wr = UA_wr_max / M_ref_max;
    Jet one(Iv(1.0));
    Jet inv_dh = j_div(one, dh, deg);
    Jet inv_dh2 = j_mul(inv_dh, inv_dh, deg);
    Jet den = j_scale(dr, V_suc, deg);
    Jet inv_den = j_div(one, den, deg);
    Jet inv_den2 = j_mul(inv_den, inv_den, deg);

    Jet m_in, dm_in_dP;
    int us[2] = {u0, u1};

    for (int c = 0; c < 2; ++c) {
        int b = 1 + 4 * c;
        Jet Tw = x[b+1], mr = x[b+3];
        Jet dT = j_sub(Tw, Te, deg);
        Jet Qe = j_scale(j_mul(mr, dT, deg), k_wr, deg);
        Jet mi = j_mul(Qe, inv_dh, deg);

        Jet dQe_dP = j_scale(j_mul(mr, dTe, deg), -k_wr, deg);
        Jet dQe_dTw = j_scale(mr, k_wr, deg);
        Jet dQe_dmr = j_scale(dT, k_wr, deg);

        Jet dmi_dP = j_mul(j_sub(j_mul(dQe_dP, dh, deg), j_mul(Qe, ddh, deg), deg), inv_dh2, deg);
        Jet dmi_dTw = j_mul(dQe_dTw, inv_dh, deg);
        Jet dmi_dmr = j_mul(dQe_dmr, inv_dh, deg);

        m_in = j_add(m_in, mi, deg);
        dm_in_dP = j_add(dm_in_dP, dmi_dP, deg);

        Jjet[b][b]     = Jet(-UA_ga * inv_MgCg);
        Jjet[b][b+2]   = Jet( UA_ga * inv_MgCg);

        Jjet[b+1][0]   = j_scale(dQe_dP, -inv_MwCw, deg);
        Jjet[b+1][b+1] = j_scale(j_add(Jet(-UA_aw), j_scale(dQe_dTw, Iv(-1.0), deg), deg), inv_MwCw, deg);
        Jjet[b+1][b+2] = Jet(UA_aw * inv_MwCw);
        Jjet[b+1][b+3] = j_scale(dQe_dmr, -inv_MwCw, deg);

        Jjet[b+2][b]   = Jet(UA_ga * inv_MaCa);
        Jjet[b+2][b+1] = Jet(UA_aw * inv_MaCa);
        Jjet[b+2][b+2] = Jet(-(UA_ga + UA_aw) * inv_MaCa);

        if (us[c] == 1) {
            Jjet[b+3][b+3] = Jet(Iv(-1.0) / tau_fill);
        } else {
            Jjet[b+3][0]   = j_scale(dmi_dP, Iv(-1.0), deg);
            Jjet[b+3][b+1] = j_scale(dmi_dTw, Iv(-1.0), deg);
            Jjet[b+3][b+3] = j_scale(dmi_dmr, Iv(-1.0), deg);
        }

        Jjet[0][b+1] = j_mul(dmi_dTw, inv_den, deg);
        Jjet[0][b+3] = j_mul(dmi_dmr, inv_den, deg);
    }

    Iv V_comp = comp * eta_vol * V_sl;
    Jet num = j_sub(j_add(m_in, Jet(m_ref_const), deg), j_scale(rho, V_comp, deg), deg);
    Jet dnum_dP = j_sub(dm_in_dP, Jet(V_comp * c_rh1), deg);
    Jet dden_dP = j_scale(ddr, V_suc, deg);
    Jjet[0][0] = j_mul(j_sub(j_mul(dnum_dP, den, deg), j_mul(num, dden_dP, deg), deg), inv_den2, deg);
}

Vec9 eval_jet(const std::array<Jet, 9>& x, int deg, const Iv& h, const std::array<Jet, 9>& x_rough) {
    Vec9 res;
    Iv hp[KMAX + 2];
    hp[0] = Iv(1.0);
    for (int k = 1; k <= deg + 1; ++k) hp[k] = hp[k-1] * h;
    for (int i = 0; i < 9; ++i) {
        Iv s(0.0);
        for (int k = 0; k <= deg; ++k) s = s + x[i].c[k] * hp[k];
        s = s + x_rough[i].c[deg + 1] * hp[deg + 1];
        res[i] = s;
    }
    return res;
}

bool rough_enclosure(const Vec9& x0, int u0, int u1, double comp, double h, Vec9& Y) {
    Vec9 f0; Mat9 J0;
    if (!eval_f_and_J(x0, u0, u1, comp, f0, J0)) return false;
    Iv H(0.0, h);
    for (int i = 0; i < 9; ++i) {
        Iv step = H * f0[i];
        double r = std::max(1e-12, 2.0 * step.rad() + 0.1 * step.mag());
        Y[i] = x0[i] + step + Iv(-r, r);
    }
    for (int iter = 0; iter < 20; ++iter) {
        Vec9 fY; Mat9 JY;
        if (!eval_f_and_J(Y, u0, u1, comp, fY, JY)) return false;
        bool ok = true;
        Vec9 Ynew;
        for (int i = 0; i < 9; ++i) {
            Ynew[i] = x0[i] + H * fY[i];
            if (!Ynew[i].finite()) return false;
            if (!(Ynew[i].lo >= Y[i].lo && Ynew[i].hi <= Y[i].hi)) ok = false;
        }
        if (ok) { Y = Ynew; return true; }
        for (int i = 0; i < 9; ++i) {
            double rad = Ynew[i].rad();
            double m = Ynew[i].mid();
            Y[i] = hull(Y[i], Iv(Iv::dn(m - 1.5*rad - 1e-12), Iv::up(m + 1.5*rad + 1e-12)));
        }
    }
    return false;
}

Mat9 mat_mul(const Mat9& A, const Mat9& B) {
    Mat9 C;
    double Ac[9][9], Ar[9][9], Bc[9][9], Br[9][9];
    for (int i = 0; i < 9; ++i)
        for (int j = 0; j < 9; ++j) {
            Ac[i][j] = A[i][j].mid(); Ar[i][j] = Iv::up(std::max(A[i][j].hi - Ac[i][j], Ac[i][j] - A[i][j].lo));
            Bc[i][j] = B[i][j].mid(); Br[i][j] = Iv::up(std::max(B[i][j].hi - Bc[i][j], Bc[i][j] - B[i][j].lo));
        }
    for (int i = 0; i < 9; ++i)
        for (int j = 0; j < 9; ++j) {
            Iv center(0.0);
            double rad = 0.0;
            for (int k = 0; k < 9; ++k) {
                center = center + Iv(Ac[i][k]) * Iv(Bc[k][j]);
                double t1 = Iv::up(std::abs(Ac[i][k]) * Br[k][j]);
                double t2 = Iv::up(Ar[i][k] * std::abs(Bc[k][j]));
                double t3 = Iv::up(Ar[i][k] * Br[k][j]);
                rad = Iv::up(rad + Iv::up(Iv::up(t1 + t2) + t3));
            }
            C[i][j] = center + Iv(-rad, rad);
        }
    return C;
}
Vec9 mat_vec(const Mat9& A, const Vec9& v) {
    Vec9 r;
    for (int i = 0; i < 9; ++i) {
        Iv s(0.0);
        for (int j = 0; j < 9; ++j) s = s + A[i][j] * v[j];
        r[i] = s;
    }
    return r;
}

bool step_variational_taylor4(const Vec9& xb, const Vec9& Yb, int u0, int u1, double comp,
                              const Iv& H_eval, double h_max, Mat9& E) {
    std::array<Jet, 9> xj, yj;
    taylor_ode(xb, u0, u1, comp, 4, xj);
    taylor_ode(Yb, u0, u1, comp, 4, yj);

    std::array<std::array<Jet, 9>, 9> Jj, Jrj;
    taylor_jacobian(xj, u0, u1, comp, 3, Jj);
    taylor_jacobian(yj, u0, u1, comp, 4, Jrj);

    Mat9 V[5];
    for (int i = 0; i < 9; ++i)
        for (int j = 0; j < 9; ++j)
            V[0][i][j] = (i == j) ? Iv(1.0) : Iv(0.0);

    for (int k = 0; k < 4; ++k) {
        Iv inv_kp1 = Iv(1.0) / Iv(double(k + 1));
        for (int i = 0; i < 9; ++i)
            for (int j = 0; j < 9; ++j) {
                Iv s(0.0);
                for (int m = 0; m <= k; ++m)
                    for (int l = 0; l < 9; ++l)
                        s = s + Jj[i][l].c[m] * V[k - m][l][j];
                V[k+1][i][j] = s * inv_kp1;
            }
    }

    Iv normJ(0.0);
    for (int i = 0; i < 9; ++i) {
        Iv rs(0.0);
        for (int j = 0; j < 9; ++j) rs = rs + Iv(0.0, Jrj[i][j].c[0].mag());
        normJ = Iv(0.0, std::max(normJ.hi, rs.hi));
    }
    Iv h_iv(h_max);
    Iv alpha = h_iv * normJ;
    if (alpha.hi >= 0.5) return false;
    Iv Bv = Iv(1.0) / (Iv(1.0) - alpha);

    Mat9 Vr[6];
    for (int i = 0; i < 9; ++i) {
        Iv rs(0.0);
        for (int l = 0; l < 9; ++l) rs = rs + Iv(0.0, Jrj[i][l].c[0].mag());
        Iv d_iv = (h_iv * rs) * Bv;
        double d = d_iv.hi;
        for (int j = 0; j < 9; ++j) {
            Iv id = (i == j) ? Iv(1.0) : Iv(0.0);
            Vr[0][i][j] = id + Iv(-d, d);
        }
    }
    for (int k = 0; k < 5; ++k) {
        Iv inv_kp1 = Iv(1.0) / Iv(double(k + 1));
        for (int i = 0; i < 9; ++i)
            for (int j = 0; j < 9; ++j) {
                Iv s(0.0);
                for (int m = 0; m <= k; ++m)
                    for (int l = 0; l < 9; ++l)
                        s = s + Jrj[i][l].c[m] * Vr[k - m][l][j];
                Vr[k+1][i][j] = s * inv_kp1;
            }
    }

    Iv hp[6];
    hp[0] = Iv(1.0);
    for (int k = 1; k <= 5; ++k) hp[k] = hp[k-1] * H_eval;
    for (int i = 0; i < 9; ++i)
        for (int j = 0; j < 9; ++j) {
            Iv s(0.0);
            for (int k = 0; k <= 4; ++k) s = s + V[k][i][j] * hp[k];
            s = s + Vr[5][i][j] * hp[5];
            if (!s.finite()) return false;
            E[i][j] = s;
        }
    return true;
}

struct LohnerState {
    Vec9 xc;
    Mat9 M;
    Vec9 r0;
    Vec9 rem;

    Vec9 box() const {
        Vec9 b = mat_vec(M, r0);
        for (int i = 0; i < 9; ++i) b[i] = xc[i] + b[i] + rem[i];
        return b;
    }
};

bool lohner_step(LohnerState& st, int u0, int u1, double comp, double h, Vec9& out_Y) {
    Vec9 Yc;
    if (!rough_enclosure(st.xc, u0, u1, comp, h, Yc)) return false;
    std::array<Jet, 9> jc, jyc;
    taylor_ode(st.xc, u0, u1, comp, 4, jc);
    taylor_ode(Yc, u0, u1, comp, 5, jyc);
    Vec9 xc_next = eval_jet(jc, 4, Iv(h), jyc);

    Vec9 xb = st.box();
    if (!rough_enclosure(xb, u0, u1, comp, h, out_Y)) return false;

    Mat9 E;
    if (!step_variational_taylor4(xb, out_Y, u0, u1, comp, Iv(h), h, E)) return false;

    Mat9 M_new = mat_mul(E, st.M);
    Vec9 Erem = mat_vec(E, st.rem);
    for (int i = 0; i < 9; ++i) {
        double m = xc_next[i].mid();
        Iv delta = xc_next[i] - Iv(m);
        st.xc[i] = Iv(m);
        st.rem[i] = Erem[i] + delta;
    }
    st.M = M_new;
    return true;
}

struct Guard {
    std::string name;
    int idx;
    Iv thr;
    int dir;
    Rat thr_rat;
};

enum RackLawType { LAW_2LVL = 0, LAW_3LVL_MID = 1 };

struct RackLaw {
    RackLawType type;
    Iv P_low, P_mid, P_high;
    Rat P_low_rat, P_mid_rat, P_high_rat;
};

std::vector<Guard> active_guards(int u0, int u1, double comp, const RackLaw& law, bool sym_mode = false) {
    std::vector<Guard> gs;
    if (u0 == 1) gs.push_back({"u0_off", 3, Iv(2.0), -1, Rat(2, 1)});
    else         gs.push_back({"u0_on",  3, Iv(5.0), +1, Rat(5, 1)});
    if (!sym_mode) {
        if (u1 == 1) gs.push_back({"u1_off", 7, Iv(2.0), -1, Rat(2, 1)});
        else         gs.push_back({"u1_on",  7, Iv(5.0), +1, Rat(5, 1)});
    }
    if (law.type == LAW_2LVL) {
        if (comp == 0.5)      gs.push_back({"c_100", 0, law.P_high, +1, law.P_high_rat});
        else if (comp == 1.0) gs.push_back({"c_50",  0, law.P_low,  -1, law.P_low_rat});
    } else {
        if (comp == 0.5) {
            gs.push_back({"c_100", 0, law.P_high, +1, law.P_high_rat});
            gs.push_back({"c_0",   0, law.P_low,  -1, law.P_low_rat});
        } else if (comp == 1.0) {
            gs.push_back({"c_50_dn", 0, law.P_mid, -1, law.P_mid_rat});
        } else if (comp == 0.0) {
            gs.push_back({"c_50_up", 0, law.P_mid, +1, law.P_mid_rat});
        }
    }
    return gs;
}

inline bool strictly_before(const Iv& x, const Guard& g) {
    return (g.dir > 0) ? (x.hi < g.thr.lo) : (x.lo > g.thr.hi);
}
inline bool strictly_past(const Iv& x, const Guard& g) {
    return (g.dir > 0) ? (x.lo > g.thr.hi) : (x.hi < g.thr.lo);
}

bool check_other_guards_tube(const Vec9& Y, const std::vector<Guard>& all_gs,
                             int target_idx, int target_dir, double& out_min_margin) {
    for (const auto& g : all_gs) {
        if (g.idx == target_idx && g.dir == target_dir) continue;
        double margin = (g.dir > 0) ? (g.thr - Y[g.idx]).lo : (Y[g.idx] - g.thr).lo;
        if (margin <= 0.0) {
            std::printf("GUARD VIOLATION on tube: non-target guard %s (idx=%d, dir=%+d) touched! Y=[%.8f, %.8f], thr=[%.8f, %.8f]\n",
                        g.name.c_str(), g.idx, g.dir, Y[g.idx].lo, Y[g.idx].hi, g.thr.lo, g.thr.hi);
            return false;
        }
        out_min_margin = std::min(out_min_margin, margin);
    }
    return true;
}

struct EventInfo {
    Iv tau_box;
    Iv tau_center;
    Iv trans_before;
    Iv trans_after;
    double P_min, P_max;
    Iv energy_J;
    double min_other_guard_margin;
    double max_box_rad;
    double min_dT_closed[2];
    Iv D_closed[2];
    Iv T_on[2];
};

bool integrate_arc_to_guard(LohnerState& st, int u0, int u1, double comp,
                            int u0_new, int u1_new, double comp_new,
                            const Guard& target, const RackLaw& law, bool sym_mode,
                            double h_step, double tmax, EventInfo& info) {
    std::vector<Guard> all_gs = active_guards(u0, u1, comp, law, sym_mode);
    bool found_target = false;
    for (const auto& g : all_gs)
        if (g.idx == target.idx && g.dir == target.dir) found_target = true;
    if (!found_target) {
        std::printf("ERROR: target guard %s is NOT active in mode (%d,%d,%.1f)!\n", target.name.c_str(), u0, u1, comp);
        return false;
    }

    Iv t_acc(0.0);
    Iv energy_acc(0.0);
    double P_min = st.box()[0].lo;
    double P_max = st.box()[0].hi;
    double min_margin = 1e9;
    double min_dT_cl[2] = {1e9, 1e9};
    Iv D_cl[2] = {Iv(0.0), Iv(0.0)};
    Iv Ton_cl[2] = {Iv(0.0), Iv(0.0)};

    Vec9 b0 = st.box();
    if (!strictly_before(b0[target.idx], target)) {
        std::printf("ERROR: box NOT strictly before target %s at arc start!\n", target.name.c_str());
        return false;
    }
    if (!check_other_guards_tube(b0, all_gs, target.idx, target.dir, min_margin)) return false;

    while (t_acc.hi < tmax) {
        LohnerState st_next = st;
        Vec9 Y_tube;
        if (!lohner_step(st_next, u0, u1, comp, h_step, Y_tube)) return false;

        if (strictly_before(Y_tube[target.idx], target)) {
            if (!check_other_guards_tube(Y_tube, all_gs, target.idx, target.dir, min_margin)) return false;
            P_min = std::min(P_min, Y_tube[0].lo);
            P_max = std::max(P_max, Y_tube[0].hi);
            energy_acc = energy_acc + eval_power_W(Y_tube[0], comp) * Iv(h_step);
            accum_closed_mass_step(Y_tube, u0, u1, Iv(h_step), min_dT_cl, D_cl, Ton_cl);
            st = st_next;
            t_acc = t_acc + Iv(h_step);
            continue;
        }

        double h_fines[4] = {1.0/128.0, 1.0/1024.0, 1.0/8192.0, 1.0/65536.0};
        for (double hf : h_fines) {
            if (hf >= h_step) continue;
            while (true) {
                LohnerState st_try = st;
                Vec9 Y_sub;
                if (!lohner_step(st_try, u0, u1, comp, hf, Y_sub)) return false;
                if (strictly_before(Y_sub[target.idx], target)) {
                    if (!check_other_guards_tube(Y_sub, all_gs, target.idx, target.dir, min_margin)) return false;
                    P_min = std::min(P_min, Y_sub[0].lo);
                    P_max = std::max(P_max, Y_sub[0].hi);
                    energy_acc = energy_acc + eval_power_W(Y_sub[0], comp) * Iv(hf);
                    accum_closed_mass_step(Y_sub, u0, u1, Iv(hf), min_dT_cl, D_cl, Ton_cl);
                    st = st_try;
                    t_acc = t_acc + Iv(hf);
                } else {
                    break;
                }
            }
        }

        Vec9 b_pre = st.box();
        if (!strictly_before(b_pre[target.idx], target)) {
            std::printf("ERROR: box touched target %s before crossing bracket!\n", target.name.c_str());
            return false;
        }

        double dt_br = 1.0 / 65536.0;
        LohnerState st_end = st;
        Vec9 Y_cross;
        bool crossed = false;
        for (int tries = 0; tries < 400; ++tries) {
            st_end = st;
            if (!lohner_step(st_end, u0, u1, comp, dt_br, Y_cross)) return false;
            if (strictly_past(st_end.box()[target.idx], target)) { crossed = true; break; }
            dt_br *= 1.5;
            if (dt_br > 0.5) break;
        }
        if (!crossed) {
            std::printf("ERROR: failed to bracket target %s strictly!\n", target.name.c_str());
            return false;
        }

        if (!check_other_guards_tube(Y_cross, all_gs, target.idx, target.dir, min_margin)) return false;
        P_min = std::min(P_min, Y_cross[0].lo);
        P_max = std::max(P_max, Y_cross[0].hi);

        Vec9 f_minus, f_plus; Mat9 Jm, Jp;
        if (!eval_f_and_J(Y_cross, u0, u1, comp, f_minus, Jm)) return false;
        if (!eval_f_and_J(Y_cross, u0_new, u1_new, comp_new, f_plus, Jp)) return false;
        Iv slope = f_minus[target.idx];
        bool trans_ok = (target.dir > 0) ? (slope.lo > 0.0) : (slope.hi < 0.0);
        if (!trans_ok) {
            std::printf("ERROR: GRAZING / wrong sign at target %s! slope=[%.5e, %.5e]\n",
                        target.name.c_str(), slope.lo, slope.hi);
            return false;
        }

        Vec9 Yc_br;
        if (!rough_enclosure(st.xc, u0, u1, comp, dt_br, Yc_br)) return false;
        std::array<Jet, 9> jc, jyc;
        taylor_ode(st.xc, u0, u1, comp, 4, jc);
        taylor_ode(Yc_br, u0, u1, comp, 5, jyc);

        Iv dt_c(0.0, dt_br);
        for (int it = 0; it < 14; ++it) {
            double dm = dt_c.mid();
            Vec9 xm = eval_jet(jc, 4, Iv(dm), jyc);
            Iv gm = xm[target.idx] - target.thr;
            Iv dt_new = Iv(dm) - gm / slope;
            Iv inter(std::max(dt_c.lo, dt_new.lo), std::min(dt_c.hi, dt_new.hi));
            if (inter.lo > inter.hi) {
                std::printf("ERROR: empty interval Newton intersection at %s!\n", target.name.c_str());
                return false;
            }
            dt_c = inter;
        }
        Vec9 xc_hit = eval_jet(jc, 4, dt_c, jyc);

        Iv dt_box(0.0, dt_br);
        energy_acc = energy_acc + eval_power_W(Y_cross[0], comp) * dt_box;
        accum_closed_mass_step(Y_cross, u0, u1, dt_box, min_dT_cl, D_cl, Ton_cl);

        Mat9 E_cross;
        if (!step_variational_taylor4(st.box(), Y_cross, u0, u1, comp, dt_box, dt_br, E_cross))
            return false;

        Mat9 P_proj;
        for (int i = 0; i < 9; ++i)
            for (int j = 0; j < 9; ++j) {
                Iv id = (i == j) ? Iv(1.0) : Iv(0.0);
                if (j == target.idx) P_proj[i][j] = id - f_minus[i] / slope;
                else P_proj[i][j] = id;
            }
        for (int j = 0; j < 9; ++j) P_proj[target.idx][j] = Iv(0.0);

        Mat9 DH_step = mat_mul(P_proj, E_cross);
        Mat9 M_new = mat_mul(DH_step, st.M);
        Vec9 rem_new = mat_vec(DH_step, st.rem);
        for (int i = 0; i < 9; ++i) {
            double m = xc_hit[i].mid();
            Iv delta = xc_hit[i] - Iv(m);
            st.xc[i] = Iv(m);
            st.rem[i] = rem_new[i] + delta;
        }
        double tm = target.thr.mid();
        st.xc[target.idx] = Iv(tm);
        st.rem[target.idx] = target.thr - Iv(tm);
        st.M = M_new;

        info.tau_box = t_acc + dt_box;
        info.tau_center = t_acc + dt_c;
        info.trans_before = slope;
        info.trans_after = f_plus[target.idx];
        info.P_min = P_min;
        info.P_max = P_max;
        info.energy_J = energy_acc;
        info.min_other_guard_margin = min_margin;
        double mr = 0.0;
        Vec9 b_fin = st.box();
        for (int i = 0; i < 9; ++i) mr = std::max(mr, b_fin[i].rad());
        info.max_box_rad = mr;
        for (int ci = 0; ci < 2; ++ci) {
            info.min_dT_closed[ci] = min_dT_cl[ci];
            info.D_closed[ci] = D_cl[ci];
            info.T_on[ci] = Ton_cl[ci];
        }
        return true;
    }
    std::printf("ERROR: tmax reached before target %s!\n", target.name.c_str());
    return false;
}

template<int N>
bool invN(double A[N][N], double Ainv[N][N]) {
    double M[N][2*N];
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j) {
            M[i][j] = A[i][j];
            M[i][j+N] = (i == j) ? 1.0 : 0.0;
        }
    for (int col = 0; col < N; ++col) {
        int piv = col;
        for (int r = col + 1; r < N; ++r)
            if (std::abs(M[r][col]) > std::abs(M[piv][col])) piv = r;
        if (std::abs(M[piv][col]) < 1e-15) return false;
        if (piv != col) for (int j = 0; j < 2*N; ++j) std::swap(M[col][j], M[piv][j]);
        double d = M[col][col];
        for (int j = 0; j < 2*N; ++j) M[col][j] /= d;
        for (int r = 0; r < N; ++r) if (r != col) {
            double f = M[r][col];
            for (int j = 0; j < 2*N; ++j) M[r][j] -= f * M[col][j];
        }
    }
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j) Ainv[i][j] = M[i][j+N];
    return true;
}

struct ArcSpec {
    int u0, u1; double c; Rat c_rat;
    int u0n, u1n; double cn; Rat cn_rat;
    Guard g;
    bool sym_uoff_gap;
};

const int SEC8[8] = {0, 1, 2, 4, 5, 6, 7, 8};
const int SWAP8[8] = {0, 5, 6, 8, 1, 2, 3, 4};
const int SEC4[4] = {0, 1, 2, 4};

struct OrbitEvalResult {
    Iv out_x8[8];
    Iv out_J8[8][8];
    Iv T_box, T_center;
    Iv power_W;
    double P_min, P_max;
    double min_other_margin;
    double min_dT_closed[2];
    Iv D_closed[2];
    Iv T_on[2];
    std::vector<EventInfo> evs;
};


bool validate_rack_law(const RackLaw& law) {
    if (law.type == LAW_2LVL) {
        if (!rat_lt(law.P_low_rat, law.P_high_rat)) {
            std::printf("ERROR: 2lvl rack law requires P_low < P_high!\n");
            return false;
        }
    } else if (law.type == LAW_3LVL_MID) {
        if (!(rat_lt(law.P_low_rat, law.P_mid_rat) && rat_lt(law.P_mid_rat, law.P_high_rat))) {
            std::printf("ERROR: 3lvl_mid rack law requires P_low < P_mid < P_high!\n");
            return false;
        }
    } else {
        return false;
    }
    return true;
}

bool validate_arc_transition_8d(const ArcSpec& a, const RackLaw& law) {
    if (a.sym_uoff_gap) return false;
    if ((a.u0 != 0 && a.u0 != 1) || (a.u1 != 0 && a.u1 != 1)) return false;
    if ((a.u0n != 0 && a.u0n != 1) || (a.u1n != 0 && a.u1n != 1)) return false;
    if (!is_admissible_comp_rat(a.c_rat) || !is_admissible_comp_rat(a.cn_rat)) return false;
    if (law.type == LAW_2LVL && (rat_eq(a.c_rat, Rat(0, 1)) || rat_eq(a.cn_rat, Rat(0, 1)))) return false;
    if (a.g.idx == 3 && a.g.dir == -1) {
        return rat_eq(a.g.thr_rat, Rat(2, 1)) && a.u0 == 1 && a.u0n == 0 && a.u1n == a.u1 && rat_eq(a.cn_rat, a.c_rat);
    }
    if (a.g.idx == 3 && a.g.dir == +1) {
        return rat_eq(a.g.thr_rat, Rat(5, 1)) && a.u0 == 0 && a.u0n == 1 && a.u1n == a.u1 && rat_eq(a.cn_rat, a.c_rat);
    }
    if (a.g.idx == 7 && a.g.dir == -1) {
        return rat_eq(a.g.thr_rat, Rat(2, 1)) && a.u1 == 1 && a.u1n == 0 && a.u0n == a.u0 && rat_eq(a.cn_rat, a.c_rat);
    }
    if (a.g.idx == 7 && a.g.dir == +1) {
        return rat_eq(a.g.thr_rat, Rat(5, 1)) && a.u1 == 0 && a.u1n == 1 && a.u0n == a.u0 && rat_eq(a.cn_rat, a.c_rat);
    }
    if (a.g.idx == 0) {
        if (a.u0n != a.u0 || a.u1n != a.u1) return false;
        if (law.type == LAW_2LVL) {
            if (rat_eq(a.c_rat, Rat(1, 2)) && rat_eq(a.cn_rat, Rat(1, 1)) && a.g.dir == +1 && rat_eq(a.g.thr_rat, law.P_high_rat)) return true;
            if (rat_eq(a.c_rat, Rat(1, 1)) && rat_eq(a.cn_rat, Rat(1, 2)) && a.g.dir == -1 && rat_eq(a.g.thr_rat, law.P_low_rat))  return true;
            return false;
        } else {
            if (rat_eq(a.c_rat, Rat(1, 2)) && rat_eq(a.cn_rat, Rat(1, 1)) && a.g.dir == +1 && rat_eq(a.g.thr_rat, law.P_high_rat)) return true;
            if (rat_eq(a.c_rat, Rat(1, 2)) && rat_eq(a.cn_rat, Rat(0, 1)) && a.g.dir == -1 && rat_eq(a.g.thr_rat, law.P_low_rat))  return true;
            if (rat_eq(a.c_rat, Rat(1, 1)) && rat_eq(a.cn_rat, Rat(1, 2)) && a.g.dir == -1 && rat_eq(a.g.thr_rat, law.P_mid_rat))  return true;
            if (rat_eq(a.c_rat, Rat(0, 1)) && rat_eq(a.cn_rat, Rat(1, 2)) && a.g.dir == +1 && rat_eq(a.g.thr_rat, law.P_mid_rat))  return true;
            return false;
        }
    }
    return false;
}

bool validate_itinerary_8d(const std::vector<ArcSpec>& arcs, const RackLaw& law, bool swap_at_end) {
    if (!validate_rack_law(law)) return false;
    if (arcs.empty()) {
        std::printf("ERROR: empty 8D hybrid itinerary!\n");
        return false;
    }
    if (arcs[0].u0 != 1) {
        std::printf("ERROR: 8D itinerary on Sigma_max must start with u0=1!\n");
        return false;
    }
    for (size_t i = 0; i < arcs.size(); ++i) {
        if (!validate_arc_transition_8d(arcs[i], law)) {
            std::printf("ERROR: invalid guard/mode transition at 8D arc %zu (%s)!\n", i + 1, arcs[i].g.name.c_str());
            return false;
        }
        if (i + 1 < arcs.size()) {
            if (arcs[i].u0n != arcs[i + 1].u0 || arcs[i].u1n != arcs[i + 1].u1 || !rat_eq(arcs[i].cn_rat, arcs[i + 1].c_rat)) {
                std::printf("ERROR: mode discontinuity between 8D arcs %zu and %zu!\n", i + 1, i + 2);
                return false;
            }
        }
    }
    const auto& last = arcs.back();
    if (!swap_at_end) {
        if (!(last.g.idx == 3 && last.g.dir == +1 && rat_eq(last.g.thr_rat, Rat(5, 1)))) {
            std::printf("ERROR: non-swapped 8D itinerary does not terminate on Sigma_max (u0_on)!\n");
            return false;
        }
        if (last.u0n != arcs[0].u0 || last.u1n != arcs[0].u1 || !rat_eq(last.cn_rat, arcs[0].c_rat)) {
            std::printf("ERROR: non-swapped 8D itinerary final mode does not close to initial mode!\n");
            return false;
        }
    } else {
        if (!(last.g.idx == 7 && last.g.dir == +1 && rat_eq(last.g.thr_rat, Rat(5, 1)))) {
            std::printf("ERROR: swapped 8D itinerary does not terminate on u1_on (Z2 half-period section)!\n");
            return false;
        }
        if (last.u1n != arcs[0].u0 || last.u0n != arcs[0].u1 || !rat_eq(last.cn_rat, arcs[0].c_rat)) {
            std::printf("ERROR: swapped 8D itinerary final mode does not close under Z2 swap!\n");
            return false;
        }
    }
    // Primitive single-cycle valve uniqueness: reconstruct the full physical cycle
    // (two half-periods when swap_at_end=true) and require exactly one contiguous open
    // and one contiguous close per physical valve per cycle.
    int open0 = 0, close0 = 0, open1 = 0, close1 = 0;
    auto tally_guard = [&](int idx, int dir) {
        if (idx == 3 && dir == +1) ++open0;
        else if (idx == 3 && dir == -1) ++close0;
        else if (idx == 7 && dir == +1) ++open1;
        else if (idx == 7 && dir == -1) ++close1;
    };
    for (const auto& a : arcs) {
        tally_guard(a.g.idx, a.g.dir);
    }
    if (swap_at_end) {
        for (const auto& a : arcs) {
            int sidx = (a.g.idx == 3) ? 7 : ((a.g.idx == 7) ? 3 : a.g.idx);
            tally_guard(sidx, a.g.dir);
        }
    }
    if (open0 != 1 || close0 != 1 || open1 != 1 || close1 != 1) {
        std::printf("ERROR: 8D primitive cycle requires exactly 1 open & 1 close per physical valve "
                    "(got open0=%d, close0=%d, open1=%d, close1=%d)!\n",
                    open0, close0, open1, close1);
        return false;
    }
    return true;
}

bool validate_itinerary_sync(const std::vector<ArcSpec>& arcs, const RackLaw& law, const Rat& c_init_rat) {
    if (!validate_rack_law(law)) return false;
    if (!is_admissible_comp_rat(c_init_rat)) {
        std::printf("ERROR: inadmissible synchronous c_init!\n");
        return false;
    }
    if (law.type == LAW_2LVL && rat_eq(c_init_rat, Rat(0, 1))) {
        std::printf("ERROR: 2lvl rack law forbids c_init = 0!\n");
        return false;
    }
    if (arcs.empty()) {
        std::printf("ERROR: empty synchronous itinerary!\n");
        return false;
    }
    if (arcs[0].u0 != 1 || arcs[0].u1 != 1 || !rat_eq(arcs[0].c_rat, c_init_rat)) {
        std::printf("ERROR: synchronous itinerary must start in mode (1,1,c_init)!\n");
        return false;
    }
    int uoff_count = 0;
    for (size_t i = 0; i < arcs.size(); ++i) {
        const auto& a = arcs[i];
        if ((a.u0 != 0 && a.u0 != 1) || (a.u1 != 0 && a.u1 != 1)) return false;
        if ((a.u0n != 0 && a.u0n != 1) || (a.u1n != 0 && a.u1n != 1)) return false;
        if (!is_admissible_comp_rat(a.c_rat) || !is_admissible_comp_rat(a.cn_rat)) return false;
        if (law.type == LAW_2LVL && (rat_eq(a.c_rat, Rat(0, 1)) || rat_eq(a.cn_rat, Rat(0, 1)))) return false;
        if (a.u0 != a.u1 || a.u0n != a.u1n) {
            std::printf("ERROR: non-synchronous valve mode at sync arc %zu!\n", i + 1);
            return false;
        }
        bool ok = false;
        if (a.g.idx == 3 && a.g.dir == -1 && rat_eq(a.g.thr_rat, Rat(2, 1))) {
            ok = (a.u0 == 1 && a.u0n == 0 && rat_eq(a.cn_rat, a.c_rat) && a.sym_uoff_gap);
            if (ok) ++uoff_count;
        } else if (a.g.idx == 3 && a.g.dir == +1 && rat_eq(a.g.thr_rat, Rat(5, 1))) {
            ok = (a.u0 == 0 && a.u0n == 1 && rat_eq(a.cn_rat, a.c_rat) && !a.sym_uoff_gap);
        } else if (a.g.idx == 0 && !a.sym_uoff_gap && a.u0n == a.u0) {
            if (law.type == LAW_2LVL) {
                ok = (rat_eq(a.c_rat, Rat(1, 2)) && rat_eq(a.cn_rat, Rat(1, 1)) && a.g.dir == +1 && rat_eq(a.g.thr_rat, law.P_high_rat)) ||
                     (rat_eq(a.c_rat, Rat(1, 1)) && rat_eq(a.cn_rat, Rat(1, 2)) && a.g.dir == -1 && rat_eq(a.g.thr_rat, law.P_low_rat));
            } else {
                ok = (rat_eq(a.c_rat, Rat(1, 2)) && rat_eq(a.cn_rat, Rat(1, 1)) && a.g.dir == +1 && rat_eq(a.g.thr_rat, law.P_high_rat)) ||
                     (rat_eq(a.c_rat, Rat(1, 2)) && rat_eq(a.cn_rat, Rat(0, 1)) && a.g.dir == -1 && rat_eq(a.g.thr_rat, law.P_low_rat))  ||
                     (rat_eq(a.c_rat, Rat(1, 1)) && rat_eq(a.cn_rat, Rat(1, 2)) && a.g.dir == -1 && rat_eq(a.g.thr_rat, law.P_mid_rat))  ||
                     (rat_eq(a.c_rat, Rat(0, 1)) && rat_eq(a.cn_rat, Rat(1, 2)) && a.g.dir == +1 && rat_eq(a.g.thr_rat, law.P_mid_rat));
            }
        }
        if (!ok) {
            std::printf("ERROR: invalid guard/mode transition at sync arc %zu (%s)!\n", i + 1, a.g.name.c_str());
            return false;
        }
        if (i + 1 < arcs.size()) {
            if (arcs[i].u0n != arcs[i + 1].u0 || !rat_eq(arcs[i].cn_rat, arcs[i + 1].c_rat)) {
                std::printf("ERROR: mode discontinuity between sync arcs %zu and %zu!\n", i + 1, i + 2);
                return false;
            }
        }
    }
    const auto& last = arcs.back();
    if (!(last.g.idx == 3 && last.g.dir == +1 && rat_eq(last.g.thr_rat, Rat(5, 1)))) {
        std::printf("ERROR: sync itinerary does not terminate on Sigma_max (u0_on)!\n");
        return false;
    }
    if (last.u0n != 1 || last.u1n != 1 || !rat_eq(last.cn_rat, c_init_rat) || uoff_count != 1) {
        std::printf("ERROR: sync itinerary does not close cleanly to (1,1,c_init) with 1 u_off event!\n");
        return false;
    }
    return true;
}

bool eval_poincare_arcs(const double x8[8], const double rad8[8], double h_step,
                        const std::vector<ArcSpec>& arcs, const RackLaw& law,
                        bool swap_at_end, OrbitEvalResult& res) {
    if (!validate_itinerary_8d(arcs, law, swap_at_end)) return false;
    LohnerState st;
    for (int i = 0; i < 9; ++i) {
        st.xc[i] = Iv(0.0); st.r0[i] = Iv(0.0); st.rem[i] = Iv(0.0);
        for (int j = 0; j < 9; ++j) st.M[i][j] = (i == j) ? Iv(1.0) : Iv(0.0);
    }
    st.xc[3] = Iv(5.0);
    for (int k = 0; k < 8; ++k) {
        st.xc[SEC8[k]] = Iv(x8[k]);
        st.r0[SEC8[k]] = Iv(-rad8[k], rad8[k]);
    }
    res.T_box = Iv(0.0); res.T_center = Iv(0.0);
    Iv E_tot(0.0);
    res.P_min = 1e9; res.P_max = -1e9; res.min_other_margin = 1e9;
    for (int ci = 0; ci < 2; ++ci) { res.min_dT_closed[ci] = 1e9; res.D_closed[ci] = Iv(0.0); res.T_on[ci] = Iv(0.0); }
    res.evs.clear();
    for (size_t a = 0; a < arcs.size(); ++a) {
        EventInfo ei;
        if (!integrate_arc_to_guard(st, arcs[a].u0, arcs[a].u1, arcs[a].c,
                                    arcs[a].u0n, arcs[a].u1n, arcs[a].cn,
                                    arcs[a].g, law, false, h_step, 700.0, ei)) {
            std::printf("  Arc %zu (%s) FAILED!\n", a + 1, arcs[a].g.name.c_str());
            return false;
        }
        res.T_box = res.T_box + ei.tau_box;
        res.T_center = res.T_center + ei.tau_center;
        E_tot = E_tot + ei.energy_J;
        res.P_min = std::min(res.P_min, ei.P_min);
        res.P_max = std::max(res.P_max, ei.P_max);
        res.min_other_margin = std::min(res.min_other_margin, ei.min_other_guard_margin);
        for (int ci = 0; ci < 2; ++ci) {
            res.min_dT_closed[ci] = std::min(res.min_dT_closed[ci], ei.min_dT_closed[ci]);
            res.D_closed[ci] = res.D_closed[ci] + ei.D_closed[ci];
            res.T_on[ci] = res.T_on[ci] + ei.T_on[ci];
        }
        res.evs.push_back(ei);
    }
    res.power_W = E_tot / res.T_box;
    Vec9 b = st.box();
    const int* out_map = swap_at_end ? SWAP8 : SEC8;
    for (int i = 0; i < 8; ++i) {
        res.out_x8[i] = b[out_map[i]];
        for (int j = 0; j < 8; ++j) res.out_J8[i][j] = st.M[out_map[i]][SEC8[j]];
    }
    return true;
}


struct ArcSummary {
    int arc;
    std::string name;
    double tau_lo, tau_hi;
    double slope_lo, slope_hi;
    double P_min, P_max;
    double min_other_margin;
};

struct TheoremSummary {
    std::string id;
    std::string kind;
    Rat h_step_rat;
    RackLaw law;
    bool swap_at_end = false;
    int period_mult = 1;
    Rat c_init_rat = Rat(0, 1);
    std::vector<ArcSpec> spec_arcs;
    double T_lo, T_hi;
    double P_min, P_max;
    double W_lo, W_hi;
    double min_other_margin;
    double krawczyk_norm;
    double min_Tw_Te_closed_lo;
    double D_closed_lo[2], D_closed_hi[2];
    double mr_star_lo[2], mr_star_hi[2];
    std::vector<double> center;
    std::vector<double> rad;
    std::vector<ArcSummary> arcs;
    bool pass;
};
static std::vector<TheoremSummary> g_summaries;

bool run_krawczyk_8d(const std::string& tid, const std::string& title, const std::string& jfile,
                     const double x_init[8], const double rad8[8], double h_step, const Rat& h_step_rat,
                     const std::vector<ArcSpec>& arcs, const RackLaw& law,
                     bool swap_at_end, int period_mult = 1) {
    int expected_pmult = swap_at_end ? 2 : 1;
    if (period_mult != expected_pmult) {
        std::printf("ERROR: period_mult=%d inconsistent with swap_at_end=%s (expected %d)!\n",
                    period_mult, swap_at_end ? "true" : "false", expected_pmult);
        return false;
    }
    for (int i = 0; i < 8; ++i) {
        if (!(rad8[i] > 0.0) || !std::isfinite(rad8[i]) || !std::isfinite(x_init[i])) return false;
    }
    double zero8[8] = {0,0,0,0,0,0,0,0};
    OrbitEvalResult r_pt, r_box;
    if (!eval_poincare_arcs(x_init, zero8, h_step, arcs, law, swap_at_end, r_pt)) return false;
    if (!eval_poincare_arcs(x_init, rad8,  h_step, arcs, law, swap_at_end, r_box)) return false;

    std::printf("\n================================================================================\n");
    std::printf("%s\n", title.c_str());
    std::printf("================================================================================\n");
    std::printf("Center x* = [%.12f, %.12f, %.12f, %.6e, %.12f, %.12f, %.12f, %.6e]\n",
                x_init[0], x_init[1], x_init[2], x_init[3], x_init[4], x_init[5], x_init[6], x_init[7]);
    Iv Tfull_box = Iv(double(period_mult)) * r_box.T_box;
    double Tfull_w_hi = (Iv(Tfull_box.hi) - Iv(Tfull_box.lo)).hi;
    std::printf("%s T* in [%s, %s] s (width<=%s s)\n",
                swap_at_end ? "Doubled Half-Return Enclosure 2*tau(B)" : "Whole-Box Period",
                fmt_floor_exact(Tfull_box.lo, 10).c_str(), fmt_ceil_exact(Tfull_box.hi, 10).c_str(),
                fmt_ceil_sci(Tfull_w_hi, 3).c_str());
    std::printf("Global Rigorous P(t) in [%s, %s] bar (ALL tubes & brackets)\n",
                fmt_floor_exact(r_box.P_min, 8).c_str(), fmt_ceil_exact(r_box.P_max, 8).c_str());
    std::printf("Min non-target active guard clearance across ALL tubes >= %s\n",
                fmt_floor_sci(r_box.min_other_margin, 6).c_str());
    std::printf("Rigorous Time-Averaged Compressor Power W_bar in [%s, %s] W\n",
                fmt_floor_exact(r_box.power_W.lo, 4).c_str(), fmt_ceil_exact(r_box.power_W.hi, 4).c_str());
    for (size_t a = 0; a < r_box.evs.size(); ++a) {
        const auto& e = r_box.evs[a];
        std::printf("  Arc %zu (%-7s): tau_box=[%s, %s], slope=[%s, %s], P=[%s, %s], min_other>=%s\n",
                    a+1, arcs[a].g.name.c_str(),
                    fmt_floor_exact(e.tau_box.lo, 6).c_str(), fmt_ceil_exact(e.tau_box.hi, 6).c_str(),
                    fmt_floor_sci(e.trans_before.lo, 4, true).c_str(), fmt_ceil_sci(e.trans_before.hi, 4, true).c_str(),
                    fmt_floor_exact(e.P_min, 5).c_str(), fmt_ceil_exact(e.P_max, 5).c_str(),
                    fmt_floor_sci(e.min_other_guard_margin, 3).c_str());
    }

    double DF_mid[8][8], A[8][8], max_Jrad = 0.0;
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j) {
            max_Jrad = std::max(max_Jrad, r_box.out_J8[i][j].rad());
            DF_mid[i][j] = ((i==j)?1.0:0.0) - r_box.out_J8[i][j].mid();
        }
    if (!invN<8>(DF_mid, A)) return false;

    Iv Mk[8][8];
    double norm_Mk = 0.0;
    for (int i = 0; i < 8; ++i) {
        double rs = 0.0;
        for (int j = 0; j < 8; ++j) {
            Iv s(0.0);
            for (int k = 0; k < 8; ++k)
                s = s + Iv(A[i][k]) * (((k==j)?Iv(1.0):Iv(0.0)) - r_box.out_J8[k][j]);
            Mk[i][j] = ((i==j)?Iv(1.0):Iv(0.0)) - s;
            rs = (Iv(rs) + (Iv(0.0, Mk[i][j].mag()) * Iv(rad8[j])) / Iv(rad8[i])).hi;
        }
        norm_Mk = std::max(norm_Mk, rs);
    }
    bool kok = (norm_Mk < 1.0);
    for (int i = 0; i < 8; ++i) {
        Iv t1(0.0), t2(0.0);
        for (int k = 0; k < 8; ++k) {
            t1 = t1 - Iv(A[i][k]) * (Iv(x_init[k]) - r_pt.out_x8[k]);
            t2 = t2 + Mk[i][k] * Iv(-rad8[k], rad8[k]);
        }
        Iv K_off = t1 + t2;
        bool inside = (K_off.lo > -rad8[i] && K_off.hi < rad8[i]);
        if (!inside) kok = false;
        std::printf("  K[%d]-x[%d] in [%s, %s] vs [-%.1e, +%.1e]  %s\n",
                    i, i, fmt_floor_sci(K_off.lo, 3, true).c_str(), fmt_ceil_sci(K_off.hi, 3, true).c_str(),
                    rad8[i], rad8[i], inside ? "INSIDE" : "FAIL");
    }
    std::printf("Max entry rad of J_box <= %s | ||I - A(I-J_box)||_w <= %s\n",
                fmt_ceil_sci(max_Jrad, 4).c_str(), fmt_ceil_exact(norm_Mk, 6).c_str());
    std::printf(">>> KRAWCZYK EXISTENCE & UNIQUENESS + FULL HYBRID ITINERARY: %s <<<\n", kok ? "CERTIFIED PASS!" : "FAIL");

    FILE* f = std::fopen(jfile.c_str(), "w");
    if (!f) { std::fprintf(stderr, "ERROR: cannot open %s\n", jfile.c_str()); return false; }
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            std::fprintf(f, "%.17e %.17e\n", r_box.out_J8[i][j].lo, r_box.out_J8[i][j].hi);
    std::fclose(f);
    std::vector<ArcSummary> arc_sums;
    for (size_t a = 0; a < arcs.size(); ++a) {
        const auto& ev = r_box.evs[a];
        arc_sums.push_back({int(a + 1), arcs[a].g.name, ev.tau_box.lo, ev.tau_box.hi,
                            ev.trans_before.lo, ev.trans_before.hi, ev.P_min, ev.P_max, ev.min_other_guard_margin});
    }
    Iv D_full[2], Ton_full[2], mr_star[2];
    double min_dT_lo = std::min(r_box.min_dT_closed[0], r_box.min_dT_closed[1]);
    if (swap_at_end) {
        D_full[0] = r_box.D_closed[0] + r_box.D_closed[1];
        D_full[1] = D_full[0];
        Ton_full[0] = r_box.T_on[0] + r_box.T_on[1];
        Ton_full[1] = Ton_full[0];
    } else {
        D_full[0] = r_box.D_closed[0]; D_full[1] = r_box.D_closed[1];
        Ton_full[0] = r_box.T_on[0];   Ton_full[1] = r_box.T_on[1];
    }
    bool mass_ok = (min_dT_lo > 0.0) &&
                   compute_periodic_mass_iv(D_full[0], Ton_full[0], mr_star[0]) &&
                   compute_periodic_mass_iv(D_full[1], Ton_full[1], mr_star[1]);
    if (!mass_ok) {
        std::printf("ERROR: periodic refrigerant mass positivity check failed!\n");
        kok = false;
    } else {
        std::printf("  Closed-valve min(Tw-Te) >= %s K | D0 in [%s, %s], D1 in [%s, %s] | mr* in [%s, %s] & [%s, %s] kg\n",
                    fmt_floor_exact(min_dT_lo, 6).c_str(),
                    fmt_floor_exact(D_full[0].lo, 4).c_str(), fmt_ceil_exact(D_full[0].hi, 4).c_str(),
                    fmt_floor_exact(D_full[1].lo, 4).c_str(), fmt_ceil_exact(D_full[1].hi, 4).c_str(),
                    fmt_floor_sci(mr_star[0].lo, 4).c_str(), fmt_ceil_sci(mr_star[0].hi, 4).c_str(),
                    fmt_floor_sci(mr_star[1].lo, 4).c_str(), fmt_ceil_sci(mr_star[1].hi, 4).c_str());
    }
    TheoremSummary ts_out;
    ts_out.id = tid; ts_out.kind = "orbit_8d";
    ts_out.h_step_rat = h_step_rat; ts_out.law = law;
    ts_out.swap_at_end = swap_at_end; ts_out.period_mult = period_mult;
    ts_out.spec_arcs = arcs; ts_out.T_lo = Tfull_box.lo; ts_out.T_hi = Tfull_box.hi;
    ts_out.P_min = r_box.P_min; ts_out.P_max = r_box.P_max;
    ts_out.W_lo = r_box.power_W.lo; ts_out.W_hi = r_box.power_W.hi;
    ts_out.min_other_margin = r_box.min_other_margin; ts_out.krawczyk_norm = norm_Mk;
    ts_out.min_Tw_Te_closed_lo = min_dT_lo;
    ts_out.D_closed_lo[0] = D_full[0].lo; ts_out.D_closed_hi[0] = D_full[0].hi;
    ts_out.D_closed_lo[1] = D_full[1].lo; ts_out.D_closed_hi[1] = D_full[1].hi;
    ts_out.mr_star_lo[0] = mr_star[0].lo; ts_out.mr_star_hi[0] = mr_star[0].hi;
    ts_out.mr_star_lo[1] = mr_star[1].lo; ts_out.mr_star_hi[1] = mr_star[1].hi;
    ts_out.center = std::vector<double>(x_init, x_init + 8);
    ts_out.rad = std::vector<double>(rad8, rad8 + 8);
    ts_out.arcs = arc_sums; ts_out.pass = kok;
    g_summaries.push_back(ts_out);
    return kok;
}

bool eval_sync_and_bouligand(const double y4[4], const double rad4[4], double h_step,
                             const std::vector<ArcSpec>& arcs, const RackLaw& law,
                             const Rat& c_init_rat, Iv out_y4[4], Iv out_J4[4][4], Iv out_Jbou8[8][8],
                             Iv out_Jpre8[8][8],
                             Iv& out_Tbox, Iv& out_pow, double& out_Pmin, double& out_Pmax,
                             double& out_min_margin,
                             double& out_min_dT_closed, Iv& out_D_closed, Iv& out_Ton) {
    if (!validate_itinerary_sync(arcs, law, c_init_rat)) return false;
    double c_init = rat_to_comp_double(c_init_rat);
    LohnerState st;
    for (int i = 0; i < 9; ++i) {
        st.xc[i] = Iv(0.0); st.r0[i] = Iv(0.0); st.rem[i] = Iv(0.0);
        for (int j = 0; j < 9; ++j) st.M[i][j] = (i == j) ? Iv(1.0) : Iv(0.0);
    }
    st.xc[0] = Iv(y4[0]); st.r0[0] = Iv(-rad4[0], rad4[0]);
    st.xc[1] = Iv(y4[1]); st.r0[1] = Iv(-rad4[1], rad4[1]);
    st.xc[2] = Iv(y4[2]); st.r0[2] = Iv(-rad4[2], rad4[2]);
    st.xc[3] = Iv(5.0);
    st.xc[4] = Iv(y4[3]); st.r0[4] = Iv(-rad4[3], rad4[3]);
    st.xc[5] = Iv(y4[1]);
    st.xc[6] = Iv(y4[2]);
    st.xc[7] = Iv(5.0);
    st.xc[8] = Iv(y4[3]);
    st.M[5][1] = Iv(1.0); st.M[6][2] = Iv(1.0); st.M[8][4] = Iv(1.0);

    Vec9 b_start = st.box();
    Vec9 f10; Mat9 J10;
    if (!eval_f_and_J(b_start, 1, 0, c_init, f10, J10)) return false;
    if (f10[7].lo <= 0.0) {
        std::printf("ERROR: Bouligand initial gap f10[7] not strictly positive!\n");
        return false;
    }
    Mat9 M_bou;
    for (int i = 0; i < 9; ++i)
        for (int j = 0; j < 9; ++j) {
            Iv id = (i == j) ? Iv(1.0) : Iv(0.0);
            M_bou[i][j] = (j == 7) ? (id - f10[i] / f10[7]) : id;
        }
    for (int j = 0; j < 9; ++j) M_bou[7][j] = Iv(0.0);

    out_Tbox = Iv(0.0);
    Iv E_tot(0.0);
    out_Pmin = 1e9; out_Pmax = -1e9; out_min_margin = 1e9;
    double min_dT_cl[2] = {1e9, 1e9};
    Iv D_cl[2] = {Iv(0.0), Iv(0.0)};
    Iv Ton_cl[2] = {Iv(0.0), Iv(0.0)};

    for (size_t a = 0; a < arcs.size(); ++a) {
        const auto& arc = arcs[a];
        std::vector<Guard> all_gs = active_guards(arc.u0, arc.u1, arc.c, law, true);
        Iv t_acc(0.0);
        auto step_both = [&](double h, LohnerState& s_io, Mat9& mb_io, Vec9& Y_out) -> bool {
            Vec9 Yc;
            if (!rough_enclosure(s_io.xc, arc.u0, arc.u1, arc.c, h, Yc)) return false;
            std::array<Jet, 9> jc, jyc;
            taylor_ode(s_io.xc, arc.u0, arc.u1, arc.c, 4, jc);
            taylor_ode(Yc, arc.u0, arc.u1, arc.c, 5, jyc);
            Vec9 xc_next = eval_jet(jc, 4, Iv(h), jyc);
            Vec9 xb = s_io.box();
            if (!rough_enclosure(xb, arc.u0, arc.u1, arc.c, h, Y_out)) return false;
            Mat9 E;
            if (!step_variational_taylor4(xb, Y_out, arc.u0, arc.u1, arc.c, Iv(h), h, E)) return false;
            Mat9 M_new = mat_mul(E, s_io.M);
            Mat9 Mb_new = mat_mul(E, mb_io);
            Vec9 Erem = mat_vec(E, s_io.rem);
            for (int i = 0; i < 9; ++i) {
                double m = xc_next[i].mid();
                s_io.xc[i] = Iv(m);
                s_io.rem[i] = Erem[i] + (xc_next[i] - Iv(m));
            }
            s_io.M = M_new;
            mb_io = Mb_new;
            return true;
        };

        if (!check_other_guards_tube(st.box(), all_gs, arc.g.idx, arc.g.dir, out_min_margin)) return false;
        if (!strictly_before(st.box()[arc.g.idx], arc.g)) return false;
        bool arc_done = false;
        while (t_acc.hi < 700.0) {
            LohnerState st_n = st; Mat9 mb_n = M_bou; Vec9 Y_tube;
            if (!step_both(h_step, st_n, mb_n, Y_tube)) return false;
            if (strictly_before(Y_tube[arc.g.idx], arc.g)) {
                if (!check_other_guards_tube(Y_tube, all_gs, arc.g.idx, arc.g.dir, out_min_margin)) return false;
                out_Pmin = std::min(out_Pmin, Y_tube[0].lo);
                out_Pmax = std::max(out_Pmax, Y_tube[0].hi);
                E_tot = E_tot + eval_power_W(Y_tube[0], arc.c) * Iv(h_step);
                accum_closed_mass_step(Y_tube, arc.u0, arc.u1, Iv(h_step), min_dT_cl, D_cl, Ton_cl);
                st = st_n; M_bou = mb_n; t_acc = t_acc + Iv(h_step);
                continue;
            }
            double h_fines[4] = {1.0/128.0, 1.0/1024.0, 1.0/8192.0, 1.0/65536.0};
            for (double hf : h_fines) {
                if (hf >= h_step) continue;
                while (true) {
                    LohnerState st_t = st; Mat9 mb_t = M_bou; Vec9 Y_sub;
                    if (!step_both(hf, st_t, mb_t, Y_sub)) return false;
                    if (strictly_before(Y_sub[arc.g.idx], arc.g)) {
                        if (!check_other_guards_tube(Y_sub, all_gs, arc.g.idx, arc.g.dir, out_min_margin)) return false;
                        out_Pmin = std::min(out_Pmin, Y_sub[0].lo);
                        out_Pmax = std::max(out_Pmax, Y_sub[0].hi);
                        E_tot = E_tot + eval_power_W(Y_sub[0], arc.c) * Iv(hf);
                        accum_closed_mass_step(Y_sub, arc.u0, arc.u1, Iv(hf), min_dT_cl, D_cl, Ton_cl);
                        st = st_t; M_bou = mb_t; t_acc = t_acc + Iv(hf);
                    } else break;
                }
            }
            if (!strictly_before(st.box()[arc.g.idx], arc.g)) return false;
            double dt_br = 1.0 / 65536.0;
            Vec9 Y_cross; bool crossed = false;
            for (int tries = 0; tries < 400; ++tries) {
                LohnerState st_e = st; Mat9 mb_e = M_bou;
                if (!step_both(dt_br, st_e, mb_e, Y_cross)) return false;
                if (strictly_past(st_e.box()[arc.g.idx], arc.g)) { crossed = true; break; }
                dt_br *= 1.5; if (dt_br > 0.5) break;
            }
            if (!crossed) return false;
            if (!check_other_guards_tube(Y_cross, all_gs, arc.g.idx, arc.g.dir, out_min_margin)) return false;
            out_Pmin = std::min(out_Pmin, Y_cross[0].lo);
            out_Pmax = std::max(out_Pmax, Y_cross[0].hi);

            Vec9 f_minus; Mat9 Jm;
            if (!eval_f_and_J(Y_cross, arc.u0, arc.u1, arc.c, f_minus, Jm)) return false;
            Iv slope = f_minus[arc.g.idx];
            if (!((arc.g.dir > 0) ? (slope.lo > 0.0) : (slope.hi < 0.0))) return false;

            Vec9 Yc_br;
            if (!rough_enclosure(st.xc, arc.u0, arc.u1, arc.c, dt_br, Yc_br)) return false;
            std::array<Jet, 9> jc, jyc;
            taylor_ode(st.xc, arc.u0, arc.u1, arc.c, 4, jc);
            taylor_ode(Yc_br, arc.u0, arc.u1, arc.c, 5, jyc);
            Iv dt_c(0.0, dt_br);
            for (int it = 0; it < 14; ++it) {
                double dm = dt_c.mid();
                Vec9 xm = eval_jet(jc, 4, Iv(dm), jyc);
                Iv dt_new = Iv(dm) - (xm[arc.g.idx] - arc.g.thr) / slope;
                dt_c = Iv(std::max(dt_c.lo, dt_new.lo), std::min(dt_c.hi, dt_new.hi));
                if (dt_c.lo > dt_c.hi) return false;
            }
            Vec9 xc_hit = eval_jet(jc, 4, dt_c, jyc);
            Iv dt_box(0.0, dt_br);
            E_tot = E_tot + eval_power_W(Y_cross[0], arc.c) * dt_box;
            accum_closed_mass_step(Y_cross, arc.u0, arc.u1, dt_box, min_dT_cl, D_cl, Ton_cl);

            Mat9 E_cross;
            if (!step_variational_taylor4(st.box(), Y_cross, arc.u0, arc.u1, arc.c, dt_box, dt_br, E_cross))
                return false;
            Mat9 P_proj;
            for (int i = 0; i < 9; ++i)
                for (int j = 0; j < 9; ++j) {
                    Iv id = (i == j) ? Iv(1.0) : Iv(0.0);
                    P_proj[i][j] = (j == arc.g.idx) ? (id - f_minus[i] / slope) : id;
                }
            for (int j = 0; j < 9; ++j) P_proj[arc.g.idx][j] = Iv(0.0);

            Mat9 DH_step = mat_mul(P_proj, E_cross);
            st.M = mat_mul(DH_step, st.M);
            M_bou = mat_mul(DH_step, M_bou);
            Vec9 rem_new = mat_vec(DH_step, st.rem);
            for (int i = 0; i < 9; ++i) {
                double m = xc_hit[i].mid();
                st.xc[i] = Iv(m);
                st.rem[i] = rem_new[i] + (xc_hit[i] - Iv(m));
            }
            double tm = arc.g.thr.mid();
            st.xc[arc.g.idx] = Iv(tm);
            st.rem[arc.g.idx] = arc.g.thr - Iv(tm);
            if (arc.sym_uoff_gap) {
                for (int i = 0; i < 8; ++i)
                    for (int j = 0; j < 8; ++j)
                        out_Jpre8[i][j] = M_bou[SEC8[i]][SEC8[j]];
                Vec9 b_hit = st.box();
                Vec9 f01; Mat9 J01;
                if (!eval_f_and_J(b_hit, 0, 1, arc.c, f01, J01)) return false;
                if (f01[7].hi >= 0.0) {
                    std::printf("ERROR: Bouligand u_off gap f01[7] not strictly negative!\n");
                    return false;
                }
                Mat9 S_off;
                for (int i = 0; i < 9; ++i)
                    for (int j = 0; j < 9; ++j) {
                        Iv id = (i == j) ? Iv(1.0) : Iv(0.0);
                        S_off[i][j] = (j == 7) ? (id - f01[i] / f01[7]) : id;
                    }
                for (int j = 0; j < 9; ++j) S_off[7][j] = Iv(0.0);
                M_bou = mat_mul(S_off, M_bou);
            }
            out_Tbox = out_Tbox + t_acc + dt_box;
            arc_done = true;
            break;
        }
        if (!arc_done) return false;
    }
    out_pow = E_tot / out_Tbox;
    out_min_dT_closed = min_dT_cl[0];
    out_D_closed = D_cl[0];
    out_Ton = Ton_cl[0];
    Vec9 bf = st.box();
    for (int i = 0; i < 4; ++i) {
        out_y4[i] = bf[SEC4[i]];
        for (int j = 0; j < 4; ++j) out_J4[i][j] = st.M[SEC4[i]][SEC4[j]];
    }
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            out_Jbou8[i][j] = M_bou[SEC8[i]][SEC8[j]];
    return true;
}

bool run_sync_bouligand_cert(const std::string& tid, const std::string& title, const std::string& jfile, const std::string& jprefile,
                             const double y4[4], const double rad4[4], double h_step, const Rat& h_step_rat,
                             const std::vector<ArcSpec>& arcs, const RackLaw& law, const Rat& c_init_rat) {
    for (int i = 0; i < 4; ++i) {
        if (!(rad4[i] > 0.0) || !std::isfinite(rad4[i]) || !std::isfinite(y4[i])) return false;
    }
    double zero4[4] = {0,0,0,0};
    Iv y_pt[4], J4_pt[4][4], Jb_pt[8][8], Jp_pt[8][8], T_pt, W_pt;
    Iv y_bx[4], J4_bx[4][4], Jb_bx[8][8], Jp_bx[8][8], T_bx, W_bx;
    double pmn_pt, pmx_pt, mm_pt, pmn_bx, pmx_bx, mm_bx;
    double dT_pt, dT_bx; Iv D_pt, Ton_pt, D_bx, Ton_bx;
    if (!eval_sync_and_bouligand(y4, zero4, h_step, arcs, law, c_init_rat, y_pt, J4_pt, Jb_pt, Jp_pt, T_pt, W_pt, pmn_pt, pmx_pt, mm_pt, dT_pt, D_pt, Ton_pt))
        return false;
    if (!eval_sync_and_bouligand(y4, rad4, h_step, arcs, law, c_init_rat, y_bx, J4_bx, Jb_bx, Jp_bx, T_bx, W_bx, pmn_bx, pmx_bx, mm_bx, dT_bx, D_bx, Ton_bx))
        return false;

    std::printf("\n================================================================================\n");
    std::printf("%s\n", title.c_str());
    std::printf("================================================================================\n");
    std::printf("Center y4_sync* = [%.12f, %.12f, %.12f, %.6e]\n", y4[0], y4[1], y4[2], y4[3]);
    double T_bx_w_hi = (Iv(T_bx.hi) - Iv(T_bx.lo)).hi;
    std::printf("Whole-Box Period T_sync* in [%s, %s] s (width<=%s s)\n",
                fmt_floor_exact(T_bx.lo, 10).c_str(), fmt_ceil_exact(T_bx.hi, 10).c_str(),
                fmt_ceil_sci(T_bx_w_hi, 3).c_str());
    std::printf("Global Rigorous P(t) in [%s, %s] bar | Min non-target guard clearance >= %s\n",
                fmt_floor_exact(pmn_bx, 8).c_str(), fmt_ceil_exact(pmx_bx, 8).c_str(),
                fmt_floor_sci(mm_bx, 4).c_str());
    std::printf("Rigorous Time-Averaged Power W_bar in [%s, %s] W\n",
                fmt_floor_exact(W_bx.lo, 4).c_str(), fmt_ceil_exact(W_bx.hi, 4).c_str());

    double DF_mid[4][4], A[4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) DF_mid[i][j] = ((i==j)?1.0:0.0) - J4_bx[i][j].mid();
    if (!invN<4>(DF_mid, A)) return false;

    Iv Mk[4][4]; double norm_Mk = 0.0;
    for (int i = 0; i < 4; ++i) {
        double rs = 0.0;
        for (int j = 0; j < 4; ++j) {
            Iv s(0.0);
            for (int k = 0; k < 4; ++k) s = s + Iv(A[i][k]) * (((k==j)?Iv(1.0):Iv(0.0)) - J4_bx[k][j]);
            Mk[i][j] = ((i==j)?Iv(1.0):Iv(0.0)) - s;
            rs = (Iv(rs) + (Iv(0.0, Mk[i][j].mag()) * Iv(rad4[j])) / Iv(rad4[i])).hi;
        }
        norm_Mk = std::max(norm_Mk, rs);
    }
    bool kok = (norm_Mk < 1.0);
    for (int i = 0; i < 4; ++i) {
        Iv t1(0.0), t2(0.0);
        for (int k = 0; k < 4; ++k) {
            t1 = t1 - Iv(A[i][k]) * (Iv(y4[k]) - y_pt[k]);
            t2 = t2 + Mk[i][k] * Iv(-rad4[k], rad4[k]);
        }
        Iv K_off = t1 + t2;
        bool inside = (K_off.lo > -rad4[i] && K_off.hi < rad4[i]);
        if (!inside) kok = false;
        std::printf("  K4[%d]-y[%d] in [%s, %s] vs [-%.1e, +%.1e]  %s\n",
                    i, i, fmt_floor_sci(K_off.lo, 3, true).c_str(), fmt_ceil_sci(K_off.hi, 3, true).c_str(),
                    rad4[i], rad4[i], inside ? "INSIDE" : "FAIL");
    }
    double max_Jbr = 0.0;
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j) max_Jbr = std::max(max_Jbr, Jb_bx[i][j].rad());
    std::printf("Max entry rad of Bouligand J+([X_sync]) <= %s | ||I - A(I-J4)||_w <= %s\n",
                fmt_ceil_sci(max_Jbr, 4).c_str(), fmt_ceil_exact(norm_Mk, 6).c_str());
    std::printf(">>> 4D SYNC KRAWCZYK + BOULIGAND J+ ENCLOSURE: %s <<<\n", kok ? "CERTIFIED PASS!" : "FAIL");
    Iv mr_s;
    bool mass_ok = (dT_bx > 0.0) && compute_periodic_mass_iv(D_bx, Ton_bx, mr_s);
    if (!mass_ok) {
        std::printf("ERROR: synchronous periodic refrigerant mass positivity check failed!\n");
        kok = false;
    } else {
        std::printf("  Closed-valve min(Tw-Te) >= %s K | D in [%s, %s] | mr* in [%s, %s] kg\n",
                    fmt_floor_exact(dT_bx, 6).c_str(),
                    fmt_floor_exact(D_bx.lo, 4).c_str(), fmt_ceil_exact(D_bx.hi, 4).c_str(),
                    fmt_floor_sci(mr_s.lo, 4).c_str(), fmt_ceil_sci(mr_s.hi, 4).c_str());
    }
    TheoremSummary ts_out;
    ts_out.id = tid; ts_out.kind = "sync_4d";
    ts_out.h_step_rat = h_step_rat; ts_out.law = law;
    ts_out.c_init_rat = c_init_rat; ts_out.spec_arcs = arcs; ts_out.T_lo = T_bx.lo; ts_out.T_hi = T_bx.hi;
    ts_out.P_min = pmn_bx; ts_out.P_max = pmx_bx;
    ts_out.W_lo = W_bx.lo; ts_out.W_hi = W_bx.hi;
    ts_out.min_other_margin = mm_bx; ts_out.krawczyk_norm = norm_Mk;
    ts_out.min_Tw_Te_closed_lo = dT_bx;
    ts_out.D_closed_lo[0] = D_bx.lo; ts_out.D_closed_hi[0] = D_bx.hi;
    ts_out.D_closed_lo[1] = D_bx.lo; ts_out.D_closed_hi[1] = D_bx.hi;
    ts_out.mr_star_lo[0] = mr_s.lo; ts_out.mr_star_hi[0] = mr_s.hi;
    ts_out.mr_star_lo[1] = mr_s.lo; ts_out.mr_star_hi[1] = mr_s.hi;
    ts_out.center = std::vector<double>(y4, y4 + 4);
    ts_out.rad = std::vector<double>(rad4, rad4 + 4);
    ts_out.arcs = {}; ts_out.pass = kok;
    g_summaries.push_back(ts_out);

    FILE* f = std::fopen(jfile.c_str(), "w");
    if (!f) { std::fprintf(stderr, "ERROR: cannot open %s\n", jfile.c_str()); return false; }
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            std::fprintf(f, "%.17e %.17e\n", Jb_bx[i][j].lo, Jb_bx[i][j].hi);
    std::fclose(f);
    FILE* fp = std::fopen(jprefile.c_str(), "w");
    if (!fp) { std::fprintf(stderr, "ERROR: cannot open %s\n", jprefile.c_str()); return false; }
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            std::fprintf(fp, "%.17e %.17e\n", Jp_bx[i][j].lo, Jp_bx[i][j].hi);
    std::fclose(fp);
    return kok;
}


static bool is_valid_utf8(const std::string& data) {
    size_t i = 0, n = data.size();
    while (i < n) {
        unsigned char b0 = static_cast<unsigned char>(data[i]);
        if (b0 <= 0x7Fu) {
            ++i;
        } else if (b0 >= 0xC2u && b0 <= 0xDFu) {
            if (i + 1 >= n) return false;
            unsigned char b1 = static_cast<unsigned char>(data[i + 1]);
            if ((b1 & 0xC0u) != 0x80u) return false;
            i += 2;
        } else if (b0 >= 0xE0u && b0 <= 0xEFu) {
            if (i + 2 >= n) return false;
            unsigned char b1 = static_cast<unsigned char>(data[i + 1]);
            unsigned char b2 = static_cast<unsigned char>(data[i + 2]);
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u) return false;
            if (b0 == 0xE0u && b1 < 0xA0u) return false;
            if (b0 == 0xEDu && b1 >= 0xA0u) return false; // UTF-16 surrogates
            i += 3;
        } else if (b0 >= 0xF0u && b0 <= 0xF4u) {
            if (i + 3 >= n) return false;
            unsigned char b1 = static_cast<unsigned char>(data[i + 1]);
            unsigned char b2 = static_cast<unsigned char>(data[i + 2]);
            unsigned char b3 = static_cast<unsigned char>(data[i + 3]);
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) return false;
            if (b0 == 0xF0u && b1 < 0x90u) return false;
            if (b0 == 0xF4u && b1 > 0x8Fu) return false;
            i += 4;
        } else {
            return false;
        }
    }
    return true;
}

static std::string json_escape(const std::string& raw) {
    std::string out;
    out.reserve(raw.size() + 2);
    out.push_back('"');
    for (size_t i = 0; i < raw.size(); ++i) {
        unsigned char c = static_cast<unsigned char>(raw[i]);
        if (c == '"') out.append("\\\"");
        else if (c == '\\') out.append("\\\\");
        else if (c == '\b') out.append("\\b");
        else if (c == '\f') out.append("\\f");
        else if (c == '\n') out.append("\\n");
        else if (c == '\r') out.append("\\r");
        else if (c == '\t') out.append("\\t");
        else if (c < 0x20u) {
            char buf[8];
            std::snprintf(buf, sizeof(buf), "\\u%04x", static_cast<unsigned int>(c));
            out.append(buf);
        } else {
            out.push_back(static_cast<char>(c));
        }
    }
    out.push_back('"');
    return out;
}

// Minimal strict zero-dependency JSON parser for external Krawczyk certificates
struct JVal {
    enum Type { JNULL, JBOOL, JNUM, JSTR, JARR, JOBJ } type = JNULL;
    bool bval = false;
    double nval = 0.0;
    long long ival = 0;
    bool is_int = false;
    std::string sval;
    std::vector<JVal> arr;
    std::map<std::string, JVal> obj;

    const JVal& at(const std::string& k) const {
        auto it = obj.find(k);
        if (it == obj.end()) {
            std::fprintf(stderr, "ERROR: missing JSON key '%s'\n", k.c_str());
            std::exit(2);
        }
        return it->second;
    }
};

struct JParser {
    const std::string& s;
    size_t pos = 0;

    void skip_ws() {
        while (pos < s.size()) {
            char ch = s[pos];
            if (ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r') ++pos;
            else break;
        }
    }
    char peek() { skip_ws(); return pos < s.size() ? s[pos] : '\0'; }
    void expect(char c) {
        skip_ws();
        if (pos >= s.size() || s[pos] != c) {
            std::fprintf(stderr, "ERROR: JSON parse expected '%c' at pos %zu\n", c, pos);
            std::exit(2);
        }
        ++pos;
    }
    uint32_t parse_hex4() {
        if (pos + 4 > s.size()) {
            std::fprintf(stderr, "ERROR: truncated \\uXXXX JSON escape at pos %zu\n", pos);
            std::exit(2);
        }
        uint32_t v = 0;
        for (int i = 0; i < 4; ++i) {
            char h = s[pos++];
            v <<= 4;
            if (h >= '0' && h <= '9') v |= static_cast<uint32_t>(h - '0');
            else if (h >= 'a' && h <= 'f') v |= static_cast<uint32_t>(10 + (h - 'a'));
            else if (h >= 'A' && h <= 'F') v |= static_cast<uint32_t>(10 + (h - 'A'));
            else {
                std::fprintf(stderr, "ERROR: invalid hex digit '%c' in \\uXXXX JSON escape\n", h);
                std::exit(2);
            }
        }
        return v;
    }
    static void append_utf8(std::string& out, uint32_t cp) {
        if (cp <= 0x7Fu) {
            out.push_back(static_cast<char>(cp));
        } else if (cp <= 0x7FFu) {
            out.push_back(static_cast<char>(0xC0u | (cp >> 6)));
            out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
        } else if (cp <= 0xFFFFu) {
            out.push_back(static_cast<char>(0xE0u | (cp >> 12)));
            out.push_back(static_cast<char>(0x80u | ((cp >> 6) & 0x3Fu)));
            out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
        } else {
            out.push_back(static_cast<char>(0xF0u | (cp >> 18)));
            out.push_back(static_cast<char>(0x80u | ((cp >> 12) & 0x3Fu)));
            out.push_back(static_cast<char>(0x80u | ((cp >> 6) & 0x3Fu)));
            out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
        }
    }
    std::string parse_str() {
        expect('"');
        std::string out;
        while (pos < s.size() && s[pos] != '"') {
            unsigned char ch = static_cast<unsigned char>(s[pos]);
            if (ch < 0x20u) {
                std::fprintf(stderr, "ERROR: unescaped control character in JSON string at pos %zu\n", pos);
                std::exit(2);
            }
            if (s[pos] == '\\') {
                ++pos;
                if (pos >= s.size()) {
                    std::fprintf(stderr, "ERROR: truncated JSON escape sequence\n");
                    std::exit(2);
                }
                char c = s[pos++];
                if (c == '"') out.push_back('"');
                else if (c == '\\') out.push_back('\\');
                else if (c == '/') out.push_back('/');
                else if (c == 'b') out.push_back('\b');
                else if (c == 'f') out.push_back('\f');
                else if (c == 'n') out.push_back('\n');
                else if (c == 'r') out.push_back('\r');
                else if (c == 't') out.push_back('\t');
                else if (c == 'u') {
                    uint32_t cp = parse_hex4();
                    if (cp >= 0xD800u && cp <= 0xDBFFu) {
                        if (pos + 2 > s.size() || s[pos] != '\\' || s[pos + 1] != 'u') {
                            std::fprintf(stderr, "ERROR: unpaired high surrogate in JSON string\n");
                            std::exit(2);
                        }
                        pos += 2;
                        uint32_t lo = parse_hex4();
                        if (lo < 0xDC00u || lo > 0xDFFFu) {
                            std::fprintf(stderr, "ERROR: invalid low surrogate in JSON string\n");
                            std::exit(2);
                        }
                        cp = 0x10000u + (((cp - 0xD800u) << 10) | (lo - 0xDC00u));
                    } else if (cp >= 0xDC00u && cp <= 0xDFFFu) {
                        std::fprintf(stderr, "ERROR: unpaired low surrogate in JSON string\n");
                        std::exit(2);
                    }
                    append_utf8(out, cp);
                } else {
                    std::fprintf(stderr, "ERROR: unsupported JSON escape sequence '\\%c'\n", c);
                    std::exit(2);
                }
            } else {
                out.push_back(s[pos++]);
            }
        }
        expect('"');
        return out;
    }
    JVal parse_val() {
        char c = peek();
        JVal v;
        if (c == '"') {
            v.type = JVal::JSTR;
            v.sval = parse_str();
            return v;
        }
        if (c == '{') {
            v.type = JVal::JOBJ;
            expect('{');
            if (peek() == '}') { expect('}'); return v; }
            while (true) {
                std::string k = parse_str();
                expect(':');
                if (v.obj.find(k) != v.obj.end()) {
                    std::fprintf(stderr, "ERROR: duplicate JSON object key '%s'\n", k.c_str());
                    std::exit(2);
                }
                v.obj.emplace(std::move(k), parse_val());
                if (peek() == ',') { expect(','); continue; }
                expect('}');
                break;
            }
            return v;
        }
        if (c == '[') {
            v.type = JVal::JARR;
            expect('[');
            if (peek() == ']') { expect(']'); return v; }
            while (true) {
                v.arr.push_back(parse_val());
                if (peek() == ',') { expect(','); continue; }
                expect(']');
                break;
            }
            return v;
        }
        if (s.compare(pos, 4, "true") == 0) {
            pos += 4; v.type = JVal::JBOOL; v.bval = true; return v;
        }
        if (s.compare(pos, 5, "false") == 0) {
            pos += 5; v.type = JVal::JBOOL; v.bval = false; return v;
        }
        if (s.compare(pos, 4, "null") == 0) {
            pos += 4; v.type = JVal::JNULL; return v;
        }
        // Strict RFC 8259 JSON number grammar: -?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?
        size_t start = pos;
        if (pos < s.size() && s[pos] == '-') ++pos;
        if (pos >= s.size() || !std::isdigit(static_cast<unsigned char>(s[pos]))) {
            std::fprintf(stderr, "ERROR: JSON unexpected token at pos %zu\n", start);
            std::exit(2);
        }
        if (s[pos] == '0') {
            ++pos;
            if (pos < s.size() && std::isdigit(static_cast<unsigned char>(s[pos]))) {
                std::fprintf(stderr, "ERROR: invalid JSON leading zero at pos %zu\n", start);
                std::exit(2);
            }
        } else {
            while (pos < s.size() && std::isdigit(static_cast<unsigned char>(s[pos]))) ++pos;
        }
        bool has_dot_or_exp = false;
        if (pos < s.size() && s[pos] == '.') {
            has_dot_or_exp = true;
            ++pos;
            if (pos >= s.size() || !std::isdigit(static_cast<unsigned char>(s[pos]))) {
                std::fprintf(stderr, "ERROR: invalid JSON fraction at pos %zu\n", start);
                std::exit(2);
            }
            while (pos < s.size() && std::isdigit(static_cast<unsigned char>(s[pos]))) ++pos;
        }
        if (pos < s.size() && (s[pos] == 'e' || s[pos] == 'E')) {
            has_dot_or_exp = true;
            ++pos;
            if (pos < s.size() && (s[pos] == '+' || s[pos] == '-')) ++pos;
            if (pos >= s.size() || !std::isdigit(static_cast<unsigned char>(s[pos]))) {
                std::fprintf(stderr, "ERROR: invalid JSON exponent at pos %zu\n", start);
                std::exit(2);
            }
            while (pos < s.size() && std::isdigit(static_cast<unsigned char>(s[pos]))) ++pos;
        }
        std::string num_s = s.substr(start, pos - start);
        v.type = JVal::JNUM;
        char* endp = nullptr;
        v.nval = std::strtod(num_s.c_str(), &endp);
        if (!endp || *endp != '\0' || !std::isfinite(v.nval)) {
            std::fprintf(stderr, "ERROR: invalid JSON number '%s'\n", num_s.c_str());
            std::exit(2);
        }
        if (!has_dot_or_exp) {
            errno = 0;
            char* iend = nullptr;
            long long iv_ll = std::strtoll(num_s.c_str(), &iend, 10);
            if (errno == 0 && iend && *iend == 0) {
                v.is_int = true;
                v.ival = static_cast<int64_t>(iv_ll);
            }
        }
        return v;
    }
};

static int parse_checked_int(const JVal& v, long long lo, long long hi, const char* field) {
    if (v.type != JVal::JNUM || !v.is_int || v.ival < lo || v.ival > hi) {
        std::fprintf(stderr, "ERROR: field '%s' must be an exact integer in [%lld, %lld]\n", field, lo, hi);
        std::exit(2);
    }
    return int(v.ival);
}
static double parse_checked_num(const JVal& v, const char* field) {
    if (v.type != JVal::JNUM || !std::isfinite(v.nval)) {
        std::fprintf(stderr, "ERROR: field '%s' must be a finite JSON number\n", field);
        std::exit(2);
    }
    return v.nval;
}
static std::string parse_checked_str(const JVal& v, const char* field) {
    if (v.type != JVal::JSTR) {
        std::fprintf(stderr, "ERROR: field '%s' must be a JSON string\n", field);
        std::exit(2);
    }
    return v.sval;
}

static std::map<std::string, Rat> g_loaded_params;

static Rat parse_rat_exact(const JVal& v) {
    if (v.type != JVal::JARR || v.arr.size() != 2 || !v.arr[0].is_int || !v.arr[1].is_int || v.arr[1].ival <= 0) {
        std::fprintf(stderr, "ERROR: expected exact integer rational [num, den] with den > 0 (no overflow)\n");
        std::exit(2);
    }
    return Rat(v.arr[0].ival, v.arr[1].ival);
}



static void load_parameters(const JVal& params) {
    if (params.type != JVal::JOBJ) {
        std::fprintf(stderr, "ERROR: certificate 'parameters' must be an object\n");
        std::exit(2);
    }
    g_loaded_params.clear();
    auto load_one = [&](const char* key, bool must_pos) -> Iv {
        Rat r = parse_rat_exact(params.at(key));
        if (must_pos && r.num <= 0) {
            std::fprintf(stderr, "ERROR: physical parameter '%s' must be strictly positive\n", key);
            std::exit(2);
        }
        g_loaded_params[key] = r;
        return Iv::rat(r.num, r.den);
    };
    M_goods     = load_one("M_goods", true);
    Cp_goods    = load_one("Cp_goods", true);
    UA_ga       = load_one("UA_ga", true);
    M_wall      = load_one("M_wall", true);
    Cp_wall     = load_one("Cp_wall", true);
    UA_aw       = load_one("UA_aw", true);
    M_air       = load_one("M_air", true);
    Cp_air      = load_one("Cp_air", true);
    UA_wr_max   = load_one("UA_wr_max", true);
    M_ref_max   = load_one("M_ref_max", true);
    tau_fill    = load_one("tau_fill", true);
    V_suc       = load_one("V_suc", true);
    V_sl        = load_one("V_sl", true);
    eta_vol     = load_one("eta_vol", true);
    Q_airload   = load_one("Q_airload", true);
    m_ref_const = load_one("m_ref_const", true);
    c_Te2       = load_one("c_Te2", false);
    c_Te1       = load_one("c_Te1", false);
    c_Te0       = load_one("c_Te0", false);
    c_dh2       = load_one("c_dh2", false);
    c_dh1       = load_one("c_dh1", false);
    c_dh0       = load_one("c_dh0", false);
    c_rh1       = load_one("c_rh1", false);
    c_rh0       = load_one("c_rh0", false);
    c_dr3       = load_one("c_dr3", false);
    c_dr2       = load_one("c_dr2", false);
    c_dr1       = load_one("c_dr1", false);
    c_dr0       = load_one("c_dr0", false);
    c_fp3       = load_one("c_fp3", false);
    c_fp2       = load_one("c_fp2", false);
    c_fp1       = load_one("c_fp1", false);
    c_fp0       = load_one("c_fp0", false);
}

static RackLaw parse_law(const JVal& lv) {
    std::string lt = lv.at("type").sval;
    RackLawType t;
    if (lt == "3lvl_mid") t = LAW_3LVL_MID;
    else if (lt == "2lvl") t = LAW_2LVL;
    else {
        std::fprintf(stderr, "ERROR: unknown rack law type '%s'\n", lt.c_str());
        std::exit(2);
    }
    Rat rl = parse_rat_exact(lv.at("P_low"));
    Rat rm = parse_rat_exact(lv.at("P_mid"));
    Rat rh = parse_rat_exact(lv.at("P_high"));
    RackLaw lw{t, Iv::rat(rl.num, rl.den), Iv::rat(rm.num, rm.den), Iv::rat(rh.num, rh.den), rl, rm, rh};
    if (!validate_rack_law(lw)) {
        std::fprintf(stderr, "ERROR: invalid rack law threshold ordering\n");
        std::exit(2);
    }
    return lw;
}

static std::vector<ArcSpec> parse_arcs(const JVal& av) {
    if (av.type != JVal::JARR) {
        std::fprintf(stderr, "ERROR: 'arcs' must be an array\n");
        std::exit(2);
    }
    std::vector<ArcSpec> out;
    for (const auto& a : av.arr) {
        if (a.type != JVal::JOBJ) {
            std::fprintf(stderr, "ERROR: arc entry must be a JSON object\n");
            std::exit(2);
        }
        if (a.at("simultaneous_u_off").type != JVal::JBOOL) {
            std::fprintf(stderr, "ERROR: simultaneous_u_off must be a JSON boolean\n");
            std::exit(2);
        }
        ArcSpec sp;
        sp.u0 = parse_checked_int(a.at("u0"), 0, 1, "u0");
        sp.u1 = parse_checked_int(a.at("u1"), 0, 1, "u1");
        sp.c_rat = parse_rat_exact(a.at("c"));
        if (!is_admissible_comp_rat(sp.c_rat)) {
            std::fprintf(stderr, "ERROR: inadmissible compressor capacity c=%lld/%lld\n",
                         (long long)sp.c_rat.num, (long long)sp.c_rat.den);
            std::exit(2);
        }
        sp.c = rat_to_comp_double(sp.c_rat);
        sp.u0n = parse_checked_int(a.at("u0_next"), 0, 1, "u0_next");
        sp.u1n = parse_checked_int(a.at("u1_next"), 0, 1, "u1_next");
        sp.cn_rat = parse_rat_exact(a.at("c_next"));
        if (!is_admissible_comp_rat(sp.cn_rat)) {
            std::fprintf(stderr, "ERROR: inadmissible compressor capacity c_next=%lld/%lld\n",
                         (long long)sp.cn_rat.num, (long long)sp.cn_rat.den);
            std::exit(2);
        }
        sp.cn = rat_to_comp_double(sp.cn_rat);
        sp.g.name = parse_checked_str(a.at("guard_name"), "guard_name");
        sp.g.idx = parse_checked_int(a.at("guard_idx"), 0, 8, "guard_idx");
        if (sp.g.idx != 0 && sp.g.idx != 3 && sp.g.idx != 7) {
            std::fprintf(stderr, "ERROR: guard_idx must be 0, 3, or 7 (got %d)\n", sp.g.idx);
            std::exit(2);
        }
        sp.g.thr_rat = parse_rat_exact(a.at("guard_val"));
        sp.g.thr = Iv::rat(sp.g.thr_rat.num, sp.g.thr_rat.den);
        sp.g.dir = parse_checked_int(a.at("guard_dir"), -1, 1, "guard_dir");
        if (sp.g.dir == 0) {
            std::fprintf(stderr, "ERROR: guard_dir must be -1 or +1\n");
            std::exit(2);
        }
        sp.sym_uoff_gap = a.at("simultaneous_u_off").bval;
        out.push_back(sp);
    }
    return out;
}

int main(int argc, char** argv) {
    if (std::fegetround() != FE_TONEAREST) {
        std::fprintf(stderr, "ERROR: IEEE-754 rounding mode must be FE_TONEAREST.\n");
        return 2;
    }

    std::string cert_path = "";
    std::string out_dir = ".";
    std::string only_id = "";
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--cert") == 0 && i + 1 < argc) {
            cert_path = argv[++i];
        } else if (std::strcmp(argv[i], "--out-dir") == 0 && i + 1 < argc) {
            out_dir = argv[++i];
        } else if (std::strcmp(argv[i], "--only") == 0 && i + 1 < argc) {
            only_id = argv[++i];
        } else if (std::strcmp(argv[i], "--test-exp") == 0 && i + 1 < argc) {
            const char* arg = argv[++i];
            errno = 0;
            char* endp = nullptr;
            double x = std::strtod(arg, &endp);
            if ((errno == ERANGE && !std::isfinite(x)) || !endp || endp == arg || *endp != '\0' || !std::isfinite(x)) {
                std::fprintf(stderr, "ERROR: invalid finite numeric argument '%s' for --test-exp\n", arg);
                return 2;
            }
            Iv e = Iv::exp_iv(Iv(x));
            std::printf("%.17e %.17e\n", e.lo, e.hi);
            return e.finite() ? 0 : 2;
        } else if (std::strcmp(argv[i], "--test-fmt") == 0 && i + 2 < argc) {
            const char* arg_x = argv[++i];
            const char* arg_d = argv[++i];
            errno = 0; char* endx = nullptr;
            double x = std::strtod(arg_x, &endx);
            if ((errno == ERANGE && !std::isfinite(x)) || !endx || endx == arg_x || *endx != '\0' || !std::isfinite(x)) {
                std::fprintf(stderr, "ERROR: invalid numeric value '%s' for --test-fmt\n", arg_x);
                return 2;
            }
            errno = 0; char* endd = nullptr;
            long d = std::strtol(arg_d, &endd, 10);
            if (errno != 0 || !endd || endd == arg_d || *endd != '\0' || d < 0 || d > 20) {
                std::fprintf(stderr, "ERROR: invalid digits '%s' for --test-fmt\n", arg_d);
                return 2;
            }
            std::printf("%s %s\n", fmt_floor_exact(x, int(d)).c_str(), fmt_ceil_exact(x, int(d)).c_str());
            return 0;
        } else if (std::strcmp(argv[i], "--test-sci") == 0 && i + 2 < argc) {
            const char* arg_x = argv[++i];
            const char* arg_d = argv[++i];
            errno = 0; char* endx = nullptr;
            double x = std::strtod(arg_x, &endx);
            if ((errno == ERANGE && !std::isfinite(x)) || !endx || endx == arg_x || *endx != '\0' || !std::isfinite(x)) {
                std::fprintf(stderr, "ERROR: invalid numeric value '%s' for --test-sci\n", arg_x);
                return 2;
            }
            errno = 0; char* endd = nullptr;
            long d = std::strtol(arg_d, &endd, 10);
            if (errno != 0 || !endd || endd == arg_d || *endd != '\0' || d < 0 || d > 20) {
                std::fprintf(stderr, "ERROR: invalid digits '%s' for --test-sci\n", arg_d);
                return 2;
            }
            std::printf("%s %s\n", fmt_floor_sci(x, int(d)).c_str(), fmt_ceil_sci(x, int(d)).c_str());
            return 0;
        } else {
            std::fprintf(stderr, "Usage: %s --cert <krawczyk_certificates.json> [--out-dir <dir>] [--only <id>]\n", argv[0]);
            return 2;
        }
    }
    if (cert_path.empty()) {
        std::fprintf(stderr, "ERROR: --cert <krawczyk_certificates.json> is required for fixed-center verification.\n");
        return 2;
    }

    std::ifstream ifs(cert_path);
    if (!ifs) {
        std::fprintf(stderr, "ERROR: cannot open certificate file '%s'\n", cert_path.c_str());
        return 2;
    }
    std::ostringstream oss;
    oss << ifs.rdbuf();
    std::string content = oss.str();
    if (!is_valid_utf8(content)) {
        std::fprintf(stderr, "ERROR: certificate file is not valid UTF-8\n");
        return 2;
    }
    std::string cert_sha256 = sha256_hex(content);
    JParser parser{content, 0};
    JVal root = parser.parse_val();
    parser.skip_ws();
    if (parser.pos != content.size()) {
        std::fprintf(stderr, "ERROR: trailing characters after JSON document\n");
        return 2;
    }

    load_parameters(root.at("parameters"));

    auto want = [&](const std::string& id) -> bool {
        return only_id.empty() || only_id == id;
    };
    auto jpath = [&](const std::string& fname) -> std::string {
        return out_dir + "/" + fname;
    };

    bool all_ok = true;
    int ran = 0;
    const auto& theorems = root.at("theorems");
    if (theorems.type != JVal::JARR) {
        std::fprintf(stderr, "ERROR: 'theorems' must be an array\n");
        return 2;
    }

    // Validate theorem ID uniqueness and reserve '_meta' BEFORE processing any theorem
    std::set<std::string> seen_tids;
    for (const auto& th : theorems.arr) {
        if (th.type != JVal::JOBJ) {
            std::fprintf(stderr, "ERROR: theorem entry must be a JSON object\n");
            return 2;
        }
        std::string tid_chk = parse_checked_str(th.at("id"), "id");
        if (tid_chk.find('\0') != std::string::npos) {
            std::fprintf(stderr, "ERROR: embedded NUL byte forbidden in theorem id\n");
            return 2;
        }
        if (tid_chk.empty() || tid_chk == "_meta") {
            std::fprintf(stderr, "ERROR: forbidden or reserved theorem id '%s'\n", tid_chk.c_str());
            return 2;
        }
        std::string jf_chk = parse_checked_str(th.at("j_file"), "j_file");
        if (jf_chk.empty() || jf_chk.find('\0') != std::string::npos) {
            std::fprintf(stderr, "ERROR: invalid or NUL-containing j_file for theorem\n");
            return 2;
        }
        if (th.obj.find("j_pre_file") != th.obj.end()) {
            std::string jpf_chk = parse_checked_str(th.at("j_pre_file"), "j_pre_file");
            if (jpf_chk.empty() || jpf_chk.find('\0') != std::string::npos) {
                std::fprintf(stderr, "ERROR: invalid or NUL-containing j_pre_file for theorem\n");
                return 2;
            }
        }
        if (!seen_tids.insert(tid_chk).second) {
            std::fprintf(stderr, "ERROR: duplicate theorem id '%s'\n", tid_chk.c_str());
            return 2;
        }
    }

    for (const auto& th : theorems.arr) {
        if (th.type != JVal::JOBJ) {
            std::fprintf(stderr, "ERROR: theorem entry must be a JSON object\n");
            return 2;
        }
        std::string tid = parse_checked_str(th.at("id"), "id");
        if (!want(tid)) continue;
        ++ran;
        std::string title = parse_checked_str(th.at("title"), "title");
        std::string kind = parse_checked_str(th.at("kind"), "kind");
        std::string jf = jpath(parse_checked_str(th.at("j_file"), "j_file"));
        Rat h_step_rat = parse_rat_exact(th.at("h_step"));
        double h_step = double(h_step_rat.num) / double(h_step_rat.den);
        if (!(h_step > 0.0) || h_step > 0.5) {
            std::fprintf(stderr, "ERROR: invalid h_step for %s\n", tid.c_str());
            return 2;
        }
        RackLaw law = parse_law(th.at("law"));
        std::vector<ArcSpec> arcs = parse_arcs(th.at("arcs"));
        if (th.at("center").type != JVal::JARR || th.at("rad").type != JVal::JARR) {
            std::fprintf(stderr, "ERROR: center and rad must be JSON arrays for %s\n", tid.c_str());
            return 2;
        }
        const auto& c_arr = th.at("center").arr;
        const auto& r_arr = th.at("rad").arr;

        if (kind == "orbit_8d") {
            if (c_arr.size() != 8 || r_arr.size() != 8) {
                std::fprintf(stderr, "ERROR: orbit_8d requires 8 center and 8 rad entries\n");
                return 2;
            }
            double x8[8], rad8[8];
            for (int k = 0; k < 8; ++k) {
                x8[k] = parse_checked_num(c_arr[k], "center");
                rad8[k] = parse_checked_num(r_arr[k], "rad");
                if (!(rad8[k] > 0.0)) {
                    std::fprintf(stderr, "ERROR: rad[%d] must be > 0 for %s\n", k, tid.c_str());
                    return 2;
                }
            }
            if (th.at("swap_at_end").type != JVal::JBOOL) {
                std::fprintf(stderr, "ERROR: malformed swap_at_end for %s\n", tid.c_str());
                return 2;
            }
            bool swap_end = th.at("swap_at_end").bval;
            int pmult = parse_checked_int(th.at("period_mult"), 1, 2, "period_mult");
            if (tid == "T2" && !swap_end) {
                std::fprintf(stderr, "ERROR: T2 requires Z2 half-period swap closure (swap_at_end=true)\n");
                return 2;
            }
            if ((tid == "T1A" || tid == "T1B") && swap_end) {
                std::fprintf(stderr, "ERROR: %s requires ordinary period-1 closure (swap_at_end=false)\n", tid.c_str());
                return 2;
            }
            all_ok &= run_krawczyk_8d(tid, title, jf,
                                      x8, rad8, h_step, h_step_rat, arcs, law, swap_end, pmult);
        } else if (kind == "sync_4d") {
            if (c_arr.size() != 4 || r_arr.size() != 4) {
                std::fprintf(stderr, "ERROR: sync_4d requires 4 center and 4 rad entries\n");
                return 2;
            }
            double y4[4], rad4[4];
            for (int k = 0; k < 4; ++k) {
                y4[k] = parse_checked_num(c_arr[k], "center");
                rad4[k] = parse_checked_num(r_arr[k], "rad");
                if (!(rad4[k] > 0.0)) {
                    std::fprintf(stderr, "ERROR: rad[%d] must be > 0 for %s\n", k, tid.c_str());
                    return 2;
                }
            }
            std::string jpf = jpath(parse_checked_str(th.at("j_pre_file"), "j_pre_file"));
            Rat c_init_rat = parse_rat_exact(th.at("c_init"));
            all_ok &= run_sync_bouligand_cert(tid, title, jf, jpf,
                                              y4, rad4, h_step, h_step_rat, arcs, law, c_init_rat);
        } else {
            std::fprintf(stderr, "ERROR: unknown theorem kind '%s'\n", kind.c_str());
            return 2;
        }
    }

    if (ran == 0) {
        all_ok = false;
        std::fprintf(stderr, "ERROR: zero theorems executed (empty theorems array or unmatched --only '%s')\n", only_id.c_str());
    }

    std::string sp = jpath("cpp_summary.json");
    FILE* sf = std::fopen(sp.c_str(), "w");
    if (!sf) {
        std::fprintf(stderr, "ERROR: cannot open %s\n", sp.c_str());
        return 2;
    }
    std::fprintf(sf, "{\n");
    std::fprintf(sf, "  \"_meta\": {\"all_pass\": %s, \"ran\": %d, \"cert_sha256\": %s, \"parameters\": {",
                 all_ok ? "true" : "false", ran, json_escape(cert_sha256).c_str());
    size_t pidx = 0;
    for (const auto& kv : g_loaded_params) {
        std::fprintf(sf, "%s: [%lld, %lld]%s",
                     json_escape(kv.first).c_str(), (long long)kv.second.num, (long long)kv.second.den,
                     (++pidx < g_loaded_params.size()) ? ", " : "");
    }
    std::fprintf(sf, "}}%s\n", g_summaries.empty() ? "" : ",");
    for (size_t i = 0; i < g_summaries.size(); ++i) {
        const auto& s = g_summaries[i];
        const char* ltype = (s.law.type == LAW_3LVL_MID) ? "3lvl_mid" : "2lvl";
        std::fprintf(sf,
            "  %s: {\"kind\": %s, \"h_step\": [%lld, %lld], "
            "\"law\": {\"type\": %s, \"P_low\": [%lld, %lld], \"P_mid\": [%lld, %lld], \"P_high\": [%lld, %lld]}, ",
            json_escape(s.id).c_str(), json_escape(s.kind).c_str(),
            (long long)s.h_step_rat.num, (long long)s.h_step_rat.den,
            json_escape(ltype).c_str(),
            (long long)s.law.P_low_rat.num, (long long)s.law.P_low_rat.den,
            (long long)s.law.P_mid_rat.num, (long long)s.law.P_mid_rat.den,
            (long long)s.law.P_high_rat.num, (long long)s.law.P_high_rat.den);
        if (s.kind == "orbit_8d") {
            std::fprintf(sf, "\"swap_at_end\": %s, \"period_mult\": %d, ",
                         s.swap_at_end ? "true" : "false", s.period_mult);
        } else {
            std::fprintf(sf, "\"c_init\": [%lld, %lld], ",
                         (long long)s.c_init_rat.num, (long long)s.c_init_rat.den);
        }
        std::fprintf(sf,
            "\"T_lo\": %.17e, \"T_hi\": %.17e, \"P_min\": %.17e, \"P_max\": %.17e, "
            "\"W_lo\": %.17e, \"W_hi\": %.17e, \"min_other_margin\": %.17e, \"krawczyk_norm\": %.17e, "
            "\"min_Tw_Te_closed_lo\": %.17e, "
            "\"D_closed\": [[%.17e, %.17e], [%.17e, %.17e]], "
            "\"mr_star\": [[%.17e, %.17e], [%.17e, %.17e]], \"center\": [",
            s.T_lo, s.T_hi, s.P_min, s.P_max,
            s.W_lo, s.W_hi, s.min_other_margin, s.krawczyk_norm,
            s.min_Tw_Te_closed_lo,
            s.D_closed_lo[0], s.D_closed_hi[0], s.D_closed_lo[1], s.D_closed_hi[1],
            s.mr_star_lo[0], s.mr_star_hi[0], s.mr_star_lo[1], s.mr_star_hi[1]);
        for (size_t k = 0; k < s.center.size(); ++k)
            std::fprintf(sf, "%.17e%s", s.center[k], (k + 1 < s.center.size()) ? ", " : "");
        std::fprintf(sf, "], \"rad\": [");
        for (size_t k = 0; k < s.rad.size(); ++k)
            std::fprintf(sf, "%.17e%s", s.rad[k], (k + 1 < s.rad.size()) ? ", " : "");
        std::fprintf(sf, "], \"spec_arcs\": [");
        for (size_t a = 0; a < s.spec_arcs.size(); ++a) {
            const auto& sp = s.spec_arcs[a];
            std::fprintf(sf,
                "{\"u0\": %d, \"u1\": %d, \"c\": [%lld, %lld], "
                "\"u0_next\": %d, \"u1_next\": %d, \"c_next\": [%lld, %lld], "
                "\"guard_idx\": %d, \"guard_val\": [%lld, %lld], \"guard_dir\": %d, "
                "\"simultaneous_u_off\": %s}%s",
                sp.u0, sp.u1, (long long)sp.c_rat.num, (long long)sp.c_rat.den,
                sp.u0n, sp.u1n, (long long)sp.cn_rat.num, (long long)sp.cn_rat.den,
                sp.g.idx, (long long)sp.g.thr_rat.num, (long long)sp.g.thr_rat.den, sp.g.dir,
                sp.sym_uoff_gap ? "true" : "false",
                (a + 1 < s.spec_arcs.size()) ? ", " : "");
        }
        std::fprintf(sf, "], \"arcs\": [");
        for (size_t a = 0; a < s.arcs.size(); ++a) {
            const auto& ar = s.arcs[a];
            std::fprintf(sf,
                "{\"arc\": %d, \"name\": %s, \"tau_lo\": %.17e, \"tau_hi\": %.17e, "
                "\"slope_lo\": %.17e, \"slope_hi\": %.17e, \"P_min\": %.17e, \"P_max\": %.17e, "
                "\"min_other_margin\": %.17e}%s",
                ar.arc, json_escape(ar.name).c_str(), ar.tau_lo, ar.tau_hi,
                ar.slope_lo, ar.slope_hi, ar.P_min, ar.P_max, ar.min_other_margin,
                (a + 1 < s.arcs.size()) ? ", " : "");
        }
        std::fprintf(sf, "], \"pass\": %s}%s\n",
            s.pass ? "true" : "false", (i + 1 < g_summaries.size()) ? "," : "");
    }
    std::fprintf(sf, "}\n");
    std::fclose(sf);

    std::printf("\n=== OVERALL C++17 CERTIFICATION STATUS: %s ===\n",
                all_ok ? "ALL CERTIFIED THEOREMS PASSED!" : "FAILED");
    if (ran == 0) return 2;
    return all_ok ? 0 : 1;
}
