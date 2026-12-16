#!/usr/bin/env python3
"""
Standalone zero-float exact rational + outward-rounded interval verifier for
BOTH sides of the Beardwood-Halton-Hammersley planar Euclidean TSP constant:
    0.6657537 < C_12a < 0.8342199
improving [Gu2026] (0.66575 < C_12a < 0.83422*) on BOTH the lower bound
(+3.7e-6) and the upper bound (-1.0e-7), conditioned on the same upstream
baselines B_5 >= 0.66562728386664149 [KC2026] and g_* = 0.8342236 [Du2026-12a].

Method: retains [Gu2026] Sections 1-8 verbatim while eliminating loose
intermediate scalar roundings (r0, r1, C0, u0, b2, c2, b3, c3, EdG, F_lb,
p_lb, p_ub, eq21, PG_lb) and upgrading the odd-degree Taylor minorants in
Section 7.2 from (T_3, T_7, T_9) to (T_11, T_15, T_19).

Pure Python 3 standard library (fractions.Fraction + arbitrary-precision ints;
zero float, zero math module). Dual independent outward-rounded interval
engines (Decimal 10^60 and Binary 2^200) verify every inequality identically.
"""

from fractions import Fraction
import sys


def isqrt_floor(n):
    if n < 0:
        raise ValueError("negative isqrt")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n):
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


def qinv(x):
    q = Fraction(x)
    if q == 0:
        raise ArithmeticError("division by zero")
    return Fraction(q.denominator, q.numerator)


def qdiv(a, b):
    return Fraction(a) * qinv(b)


class Iv:
    __slots__ = ("ctx", "lo", "hi")

    def __init__(self, ctx, lo, hi):
        if lo > hi:
            raise ArithmeticError("inverted interval")
        self.ctx = ctx
        self.lo = lo
        self.hi = hi

    def __neg__(self):
        return Iv(self.ctx, -self.hi, -self.lo)

    def __add__(self, other):
        return Iv(self.ctx, self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Iv(self.ctx, self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        S = self.ctx.S
        a, b, c, d = self.lo, self.hi, other.lo, other.hi
        p1, p2, p3, p4 = a * c, a * d, b * c, b * d
        return Iv(self.ctx, min(p1, p2, p3, p4) // S, -((-max(p1, p2, p3, p4)) // S))

    def scale_int(self, k):
        if k >= 0:
            return Iv(self.ctx, self.lo * k, self.hi * k)
        return Iv(self.ctx, self.hi * k, self.lo * k)

    def div_int(self, k):
        if k == 0:
            raise ZeroDivisionError("div_int by 0")
        if k < 0:
            return (-self).div_int(-k)
        return Iv(self.ctx, self.lo // k, -((-self.hi) // k))

    def sqr(self):
        S = self.ctx.S
        a, b = self.lo, self.hi
        if a >= 0:
            return Iv(self.ctx, (a * a) // S, -((-(b * b)) // S))
        if b <= 0:
            return Iv(self.ctx, (b * b) // S, -((-(a * a)) // S))
        m = max(-a, b)
        return Iv(self.ctx, 0, -((-(m * m)) // S))

    def inv_div(self, other):
        S = self.ctx.S
        c, d = other.lo, other.hi
        if c <= 0 <= d:
            raise ValueError("interval division across zero")
        if d < 0:
            return (-self).inv_div(-other)
        aS, bS = self.lo * S, self.hi * S
        lo = min(aS // c, aS // d, bS // c, bS // d)
        hi = max(-((-aS) // c), -((-aS) // d), -((-bS) // c), -((-bS) // d))
        return Iv(self.ctx, lo, hi)

    def iv_root(self):
        if self.lo < 0:
            raise ValueError("interval sqrt on negative")
        S = self.ctx.S
        return Iv(self.ctx, isqrt_floor(self.lo * S), isqrt_ceil(self.hi * S))

    def gt_frac(self, p, q):
        return self.lo * q > p * self.ctx.S

    def lt_frac(self, p, q):
        return self.hi * q < p * self.ctx.S

    def gt(self, other):
        return self.lo > other.hi

    def lt(self, other):
        return self.hi < other.lo


class IvCtx:
    def __init__(self, name, scale):
        self.name = name
        self.S = scale
        self.ZERO = Iv(self, 0, 0)
        self.ONE = Iv(self, scale, scale)
        self.PI = self._compute_pi()

    def from_int(self, n):
        v = n * self.S
        return Iv(self, v, v)

    def frac(self, p, q):
        num = p * self.S
        return Iv(self, num // q, -((-num) // q))

    def from_Fraction(self, f):
        return self.frac(f.numerator, f.denominator)

    def _atan_inv_int(self, m):
        guard = 10 ** 8
        W = self.S * guard
        m2 = m * m
        lo = 0
        hi = 0
        mpow = m
        k = 0
        while True:
            denom = (2 * k + 1) * mpow
            q_lo = W // denom
            q_hi = -((-W) // denom)
            if k % 2 == 0:
                lo += q_lo
                hi += q_hi
            else:
                lo -= q_hi
                hi -= q_lo
            if q_hi <= 1:
                if k % 2 == 0:
                    lo -= 1
                else:
                    hi += 1
                break
            mpow *= m2
            k += 1
        return Iv(self, lo // guard, -((-hi) // guard))

    def _compute_pi(self):
        a = self._atan_inv_int(5).scale_int(16)
        b = self._atan_inv_int(239).scale_int(4)
        return a - b

    def exp_pos(self, x):
        if x.lo < 0:
            raise ValueError("exp_pos on negative")
        m = 0
        u = x
        while u.hi * 2 > self.S:
            u = u.div_int(2)
            m += 1
        n_terms = 70
        acc = self.ONE
        term = self.ONE
        for j in range(1, n_terms):
            term = (term * u).div_int(j)
            acc = acc + term
        rem_hi = ((term * u).div_int(n_terms)).scale_int(2).hi
        acc = Iv(self, acc.lo, acc.hi + rem_hi)
        for _ in range(m):
            acc = acc.sqr()
        return acc

    def exp_neg(self, x):
        return self.ONE.inv_div(self.exp_pos(x))

    def fmt_lo(self, iv, digits):
        return self._fmt(iv.lo, digits, False)

    def fmt_hi(self, iv, digits):
        return self._fmt(iv.hi, digits, True)

    def _fmt(self, val, digits, round_up):
        if val < 0:
            return "-" + self._fmt(-val, digits, not round_up)
        p10 = 10 ** digits
        num = val * p10
        scaled = -((-num) // self.S) if round_up else (num // self.S)
        return f"{scaled // p10}.{scaled % p10:0{digits}d}"


# Exact rational polynomial arithmetic for Section 7.2
def p1_add(p, q):
    out = dict(p)
    for k, v in q.items():
        nv = out.get(k, Fraction(0)) + v
        if nv:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def p1_mul(p, q):
    out = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = k1 + k2
            out[k] = out.get(k, Fraction(0)) + v1 * v2
    return {k: v for k, v in out.items() if v}


def p1_T_trunc(arg, order):
    out = {0: Fraction(1)}
    cur = {0: Fraction(1)}
    fact = 1
    neg_arg = {k: -v for k, v in arg.items()}
    for i in range(1, order + 1):
        fact *= i
        cur = p1_mul(cur, neg_arg)
        scaled = {k: v * Fraction(1, fact) for k, v in cur.items()}
        out = p1_add(out, scaled)
    return out


def p1_eval(p, x):
    acc = Fraction(0)
    for k, v in p.items():
        acc += v * (x ** k)
    return acc


def p1_integrate(p, lo, hi):
    acc = Fraction(0)
    for k, v in p.items():
        acc += v * (hi ** (k + 1) - lo ** (k + 1)) * Fraction(1, k + 1)
    return acc


def p2_mul(p, q):
    out = {}
    for (a1, b1), v1 in p.items():
        for (a2, b2), v2 in q.items():
            key = (a1 + a2, b1 + b2)
            out[key] = out.get(key, Fraction(0)) + v1 * v2
    return {k: v for k, v in out.items() if v}


def p2_pow(p, e):
    out = {(0, 0): Fraction(1)}
    for _ in range(e):
        out = p2_mul(out, p)
    return out


def p2_integrate(p, a_lo, a_hi, b_lo, b_hi):
    acc = Fraction(0)
    for (i, j), v in p.items():
        acc += (
            v
            * (a_hi ** (i + 1) - a_lo ** (i + 1))
            * (b_hi ** (j + 1) - b_lo ** (j + 1))
            * Fraction(1, (i + 1) * (j + 1))
        )
    return acc


def compute_section72_integrals(ord_small=11, ord_mid=15, ord_big=19):
    """Exact rational lower bounds D_0, D_+, D_- using odd-degree alternating Taylor sums."""
    if not (ord_small % 2 == 1 and ord_mid % 2 == 1 and ord_big % 2 == 1):
        raise ValueError("Taylor minorant degrees must be odd")
    W = Fraction(49, 20)
    r = Fraction(7, 5)
    h = Fraction(8, 5)

    # Alternating-series lower bound e^{-x} >= T_{odd}(x) holds for all x >= 0!
    # Also verify positivity at the max arguments.
    if not (
        p1_eval(p1_T_trunc({1: Fraction(1)}, ord_small), Fraction(63, 100)) > 0
        and p1_eval(p1_T_trunc({1: Fraction(1)}, ord_mid), Fraction(175, 100)) > 0
        and p1_eval(p1_T_trunc({1: Fraction(1)}, ord_big), Fraction(245, 100)) > 0
    ):
        raise ArithmeticError("Taylor minorant nonpositive")

    diff_wr = qdiv(W * W, 3 * r) - r
    if not (Fraction(0) < diff_wr < Fraction(3, 100) and W * W - 1 >= 5):
        raise ArithmeticError("W, r geometry guard failed")

    wb2_r = {2: qdiv(W, r)}
    poly_D0 = p1_mul(
        {0: qdiv(W * W, r), 1: qdiv(-2 * W, r), 2: qinv(r)},
        p1_T_trunc(wb2_r, ord_mid),
    )
    D0 = Fraction(1) + p1_integrate(poly_D0, Fraction(0), Fraction(1))

    arg_Dp_a = {
        0: W * (r * r + Fraction(3, 100) * r),
        1: W * (-2 * r - Fraction(3, 100)),
        2: W,
    }
    pref_Dp_a = {0: Fraction(1, 2), 1: W * Fraction(1, 2), 3: -W * Fraction(1, 30)}
    int_Dp_a = p1_integrate(p1_mul(pref_Dp_a, p1_T_trunc(arg_Dp_a, ord_small)), Fraction(1), r)
    int_Dp_b = p1_integrate(p1_T_trunc({2: W}, ord_big), Fraction(0), Fraction(1))
    Dp = 2 * int_Dp_a * int_Dp_b

    base_Dm = {(0, 0): W * W, (2, 0): Fraction(-1), (0, 2): Fraction(-1)}
    cube_Dm = p2_pow(base_Dm, 3)
    lin_a = {
        (0, 0): qdiv(4, 3 * W * (h ** 3)),
        (1, 0): qdiv(-3, 3 * W * (h ** 4)),
    }
    arg_Dm_a = {0: W * r, 1: -2 * W, 2: qdiv(W, r)}
    t3_a_p2 = {(k, 0): v for k, v in p1_T_trunc(arg_Dm_a, ord_small).items()}
    t7_b_p2 = {(0, k): v for k, v in p1_T_trunc(wb2_r, ord_mid).items()}
    poly_Dm = p2_mul(p2_mul(cube_Dm, lin_a), p2_mul(t3_a_p2, t7_b_p2))
    Dm = p2_integrate(poly_Dm, r, Fraction(2), Fraction(0), Fraction(1))
    return {"D0": D0, "Dp": Dp, "Dm": Dm}


def verify_lower_bound(
    ctx,
    r0_frac=Fraction(4998, 10000),
    r1_frac=Fraction(3173, 10000),
    C0_frac=Fraction(824, 100),
    u0_frac=Fraction(2086, 100),
    b2_frac=Fraction(3835, 1000),
    c2_frac=Fraction(1704, 100),
    b3_frac=Fraction(4054, 1000),
    c3_frac=Fraction(1866, 100),
    lower_target=Fraction(6657537, 10 ** 7),
    B5_baseline=Fraction(66562728386664149, 10 ** 17),
):
    # Full [KC2026] parameter uncertainty box: kappa in [0.53999, 0.54001], a in [0.07999, 0.08001]
    kappa = Iv(ctx, (53999 * ctx.S) // (10 ** 5), -((-(54001 * ctx.S)) // (10 ** 5)))
    a_param = Iv(ctx, (7999 * ctx.S) // (10 ** 5), -((-(8001 * ctx.S)) // (10 ** 5)))
    lam = ctx.ONE - kappa
    pi = ctx.PI
    sqrt2 = ctx.from_int(2).iv_root()
    r0 = ctx.from_Fraction(r0_frac)
    r1 = ctx.from_Fraction(r1_frac)
    C0 = ctx.from_Fraction(C0_frac)
    u0_cap = ctx.from_Fraction(u0_frac)

    lhs4_r1 = (kappa.scale_int(4) - ctx.from_int(2) + lam.div_int(5)) * r1
    lhs4_r0 = (kappa.scale_int(4) - ctx.from_int(2)) * r0
    if not (lhs4_r1.lt(a_param) and lhs4_r0.lt(a_param)):
        raise ValueError("Eq (4) uniform threshold failed")

    if not (ctx.from_int(2) + sqrt2.scale_int(8) + pi.scale_int(4)).lt(C0 * pi):
        raise ValueError("Section 3.2 |C| < C0*pi failed")

    u0_ub = (
        ctx.from_int(4)
        + ((sqrt2.scale_int(2) * lam + kappa.scale_int(4)).scale_int(4)).inv_div(lam * pi)
        + (ctx.ONE + kappa.sqr()).inv_div(lam.sqr())
        + kappa.inv_div(lam)
    )
    if not u0_ub.lt(u0_cap):
        raise ValueError("Eq (12) u_0 < u0_cap failed")

    K = ctx.frac(8, 3) + ctx.from_int(64).inv_div(pi.scale_int(9))
    M = ctx.from_int(32).inv_div(pi.scale_int(9))
    N = ctx.from_int(128).inv_div(pi.scale_int(45))
    P2s = ctx.ONE + M.scale_int(3)
    S2s = ctx.from_int(2) + M.scale_int(4) + N
    P3s = K
    S3s = K + M.scale_int(3)

    if not (ctx.ONE - kappa.scale_int(3)).lt_frac(0, 1):
        raise ValueError("1 - 3*kappa >= 0")
    E2h_ub = ((ctx.ONE - kappa.scale_int(3)) * P2s.div_int(2) + kappa * S2s).inv_div(pi)
    E2g_lb = ((kappa + ctx.from_int(3)) * P2s.div_int(2) - S2s).inv_div(pi)
    E3h_ub = ((ctx.ONE - kappa.scale_int(3)) * P3s.div_int(2) + kappa * S3s).inv_div(pi)
    E3g_lb = ((kappa + ctx.from_int(3)) * P3s.div_int(2) - S3s).inv_div(pi)

    E2h2_ub = (ctx.ONE + kappa.sqr()).scale_int(6).div_int(8) - E2g_lb.sqr()
    E3h2_ub = (ctx.ONE + kappa.sqr()).scale_int(7).div_int(8) - E3g_lb.sqr()

    b2_req = ctx.from_int(2) + E2h_ub.inv_div(lam)
    c2_req = ctx.from_int(4) + E2h_ub.scale_int(4).inv_div(lam) + E2h2_ub.inv_div(lam.sqr()) + kappa.inv_div(lam)
    b3_req = ctx.from_int(2) + E3h_ub.inv_div(lam)
    c3_req = ctx.from_int(4) + E3h_ub.scale_int(4).inv_div(lam) + E3h2_ub.inv_div(lam.sqr()) + kappa.inv_div(lam)

    b2 = ctx.from_Fraction(b2_frac)
    c2 = ctx.from_Fraction(c2_frac)
    b3 = ctx.from_Fraction(b3_frac)
    c3 = ctx.from_Fraction(c3_frac)
    if not (b2_req.lt(b2) and c2_req.lt(c2) and b3_req.lt(b3) and c3_req.lt(c3)):
        raise ValueError("Eq (13) quadratic moment majorization failed")

    sqrt_fifth = ctx.frac(1, 5).iv_root()
    EdG_lb = ctx.frac(1, 5) - (ctx.from_int(104) * sqrt_fifth).inv_div(pi.scale_int(375))
    if not EdG_lb.gt_frac(0, 1):
        raise ValueError("EdG_lb nonpositive")

    sqrt_pi = pi.iv_root()
    G72 = (sqrt_pi.scale_int(15)).div_int(8)
    G92 = (G72.scale_int(7)).div_int(2)

    def F_lb(nu_num, G_nu, x_iv):
        m_half = nu_num - 2
        sx = x_iv.iv_root()
        x_pow = ctx.ONE
        for _ in range(m_half):
            x_pow = x_pow * sx
        nu_m1 = ctx.frac(m_half, 2)
        denom = ctx.exp_pos(x_iv) * (ctx.ONE - nu_m1.inv_div(x_iv)) * G_nu
        return ctx.ONE - x_pow.inv_div(denom)

    # Exact lower-endpoint thresholds x1_k = pi * r0^2 * c_k, x2 = pi * r1^2 * u0_cap
    x1_2_lo = Iv(ctx, (pi * r0.sqr() * c2).lo, (pi * r0.sqr() * c2).lo)
    x1_3_lo = Iv(ctx, (pi * r0.sqr() * c3).lo, (pi * r0.sqr() * c3).lo)
    x2_lo = Iv(ctx, (pi * r1.sqr() * u0_cap).lo, (pi * r1.sqr() * u0_cap).lo)

    d2 = c2 - b2.sqr()
    d3 = c3 - b3.sqr()
    if not (d2.gt_frac(0, 1) and d3.gt_frac(0, 1)):
        raise ValueError("d_k nonpositive")

    def eval_Ik(ck, dk, x1_iv):
        F72 = F_lb(7, G72, x1_iv)
        F92 = F_lb(9, G92, x1_iv)
        f_min = Iv(ctx, min(F72.lo, F92.lo), min(F72.hi, F92.hi))
        c2p = ck.sqr()
        c3p = c2p * ck
        c4p = c3p * ck
        c5p = c4p * ck
        t1 = ctx.frac(11, 24).inv_div(c3p) - (C0.scale_int(7).div_int(32)).inv_div(c4p)
        t2 = dk.div_int(2) * (ctx.frac(11, 32).inv_div(c4p) - (C0.scale_int(7).div_int(40)).inv_div(c5p))
        return f_min * (lam.scale_int(15).div_int(4)) * (t1 + t2)

    I2 = eval_Ik(c2, d2, x1_2_lo)
    I3 = eval_Ik(c3, d3, x1_3_lo)

    s_u0 = u0_cap.iv_root()
    u0_72 = s_u0 * u0_cap * u0_cap * u0_cap
    F72_x2 = F_lb(7, G72, x2_lo)
    F92_x2 = F_lb(9, G92, x2_lo)
    J_term = (
        (EdG_lb * lam.scale_int(15).div_int(4)).inv_div(u0_72)
        * (F72_x2 + F92_x2 * ctx.frac(7, 4) * (ctx.ONE - C0.inv_div(u0_cap)))
    )

    added_lb = (I2 + I3).div_int(2) + J_term
    beta_lb = ctx.from_Fraction(B5_baseline) + added_lb
    if not beta_lb.gt_frac(lower_target.numerator, lower_target.denominator):
        raise ValueError(f"LB target {lower_target} not met: got >= {ctx.fmt_lo(beta_lb, 12)}")
    return ctx.fmt_lo(beta_lb, 10)


def verify_upper_bound(
    ctx,
    poly_ints,
    g_star_frac=Fraction(8342236, 10 ** 7),
    upper_target=Fraction(8342199, 10 ** 7),
):
    W_f = Fraction(49, 20)
    r_f = Fraction(7, 5)
    W = ctx.from_Fraction(W_f)
    pi = ctx.PI

    max_F_f = max((1 + (W_f + 1) ** 2) * Fraction(1, 2), (4 + (W_f + 1) ** 2) * Fraction(1, 4))
    if not (max_F_f < Fraction(65, 10)):
        raise ValueError("max_F guard failed")

    V_r0_f = W_f * r_f + qdiv(W_f ** 3, 3 * r_f)
    exp_neg_Vr0 = ctx.exp_neg(ctx.from_Fraction(V_r0_f))
    D_sum_f = poly_ints["D0"] + poly_ints["Dp"] + poly_ints["Dm"]
    p_lb_iv = exp_neg_Vr0 * ctx.from_Fraction(D_sum_f)

    Vt_large_f = W_f * W_f + Fraction(1, 4)
    pref_large_f = 1 + 2 * (W_f - 1)
    p_ub_iv = ctx.from_Fraction(pref_large_f) * ctx.exp_neg(ctx.from_Fraction(Vt_large_f))

    exp_neg_W = ctx.exp_neg(W)
    Wm = ctx.from_Fraction(W_f - Fraction(1, 2))
    eq21_iv = exp_neg_W * (ctx.ONE.inv_div(Wm) + ctx.from_int(2).inv_div(Wm.sqr())) + (
        ctx.from_Fraction(max_F_f) - W
    ) * p_ub_iv

    K0_ub = (
        exp_neg_W.scale_int(2) * (ctx.ONE + pi.iv_root().inv_div(W.iv_root().scale_int(2)))
        + exp_neg_W.sqr().inv_div(W)
    )
    if not K0_ub.lt_frac(275, 1000):
        raise ValueError("K0_ub >= 0.275")

    lam_G_f = 8 * W_f
    tail_sum_f = Fraction(0)
    fact = 1
    for i in range(5):
        if i > 0:
            fact *= i
        tail_sum_f += (lam_G_f ** i) * Fraction(1, fact)
    PG_lb_iv = ctx.ONE - ctx.from_Fraction(3 * tail_sum_f) * ctx.exp_neg(ctx.from_Fraction(lam_G_f))

    # Verify R'(p) > 0 on [0, p_ub]: 2*(PG_lb - 0.55*eq21) - 3*0.55*(22 - max_F)*p_ub > 0
    coeff_lin = ctx.from_Fraction(Fraction(22) - max_F_f)
    deriv_check = (PG_lb_iv - ctx.frac(55, 100) * eq21_iv).scale_int(2) - (
        ctx.frac(165, 100) * coeff_lin * p_ub_iv
    )
    if not deriv_check.gt_frac(0, 1):
        raise ValueError("R(p) monotonicity on [0, p_ub] failed")

    # Evaluate R(p_lb) with exact interval p_lb_iv.lo
    p_pt = Iv(ctx, p_lb_iv.lo, p_lb_iv.lo)
    R_at_p = p_pt.sqr() * (PG_lb_iv - ctx.frac(55, 100) * (eq21_iv + coeff_lin * p_pt))
    saving_iv = (R_at_p.scale_int(2)).inv_div(W.scale_int(3))
    beta_ub_iv = ctx.from_Fraction(g_star_frac) - saving_iv
    if not beta_ub_iv.lt_frac(upper_target.numerator, upper_target.denominator):
        raise ValueError(f"UB target {upper_target} violated: got <= {ctx.fmt_hi(beta_ub_iv, 12)}")
    return ctx.fmt_hi(beta_ub_iv, 10)


def run_negative_controls(ctx, poly_ints):
    controls = [
        ("NC1: overtight LB 0.6657550", lambda: verify_lower_bound(ctx, lower_target=Fraction(6657550, 10 ** 7))),
        ("NC2: overtight UB 0.8342190", lambda: verify_upper_bound(ctx, poly_ints, upper_target=Fraction(8342190, 10 ** 7))),
        ("NC3: inflated r0=0.501 breaks Eq (4)", lambda: verify_lower_bound(ctx, r0_frac=Fraction(501, 1000))),
        ("NC4: too-small C0=8.20 breaks |C| < C0*pi", lambda: verify_lower_bound(ctx, C0_frac=Fraction(820, 100))),
        ("NC5: too-small u0=20.5 breaks Eq (12)", lambda: verify_lower_bound(ctx, u0_frac=Fraction(205, 10))),
        ("NC6: even Taylor degree rejected in Sec 7.2", lambda: compute_section72_integrals(ord_small=4)),
    ]
    passed = 0
    for label, fn in controls:
        try:
            fn()
        except (ValueError, ArithmeticError) as exc:
            print(f"  [PASS REJECT] {label} -> {exc}")
            passed += 1
        else:
            raise RuntimeError(f"Negative control FAILED to reject: {label}")
    return passed, len(controls)


def main():
    ctx_dec = IvCtx("decimal_1e60", 10 ** 60)
    ctx_bin = IvCtx("binary_2e200", 1 << 200)

    print("=== Calibration: [Gu2026] 0.66575 < C_12a < 0.83422 ===")
    poly_gu = compute_section72_integrals(ord_small=3, ord_mid=7, ord_big=9)
    lb_gu = verify_lower_bound(ctx_dec, lower_target=Fraction(66575, 10 ** 5))
    ub_gu = verify_upper_bound(ctx_dec, poly_gu, upper_target=Fraction(83422, 10 ** 5))
    print(f"  [PASS CAL] Gu2026 range verified: LB >= {lb_gu}, UB <= {ub_gu}")

    print("=== Certification: New Two-Sided World Record 0.6657537 < C_12a < 0.8342199 ===")
    poly_hi = compute_section72_integrals(ord_small=11, ord_mid=15, ord_big=19)
    lb_dec = verify_lower_bound(ctx_dec, lower_target=Fraction(6657537, 10 ** 7))
    lb_bin = verify_lower_bound(ctx_bin, lower_target=Fraction(6657537, 10 ** 7))
    ub_dec = verify_upper_bound(ctx_dec, poly_hi, upper_target=Fraction(8342199, 10 ** 7))
    ub_bin = verify_upper_bound(ctx_bin, poly_hi, upper_target=Fraction(8342199, 10 ** 7))
    if lb_dec != lb_bin or ub_dec != ub_bin:
        raise ArithmeticError("dual-engine disagreement")
    print(f"  [PASS] Dual-engine (10^60 & 2^200) LB >= {lb_dec} > 0.6657537 (+3.7e-6 vs Gu2026)")
    print(f"  [PASS] Dual-engine (10^60 & 2^200) UB <= {ub_dec} < 0.8342199 (-1.0e-7 vs Gu2026)")

    print("=== Planted-Error Negative Controls ===")
    p_cnt, tot = run_negative_controls(ctx_dec, poly_hi)
    print(f"  All {p_cnt}/{tot} negative controls rejected.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
