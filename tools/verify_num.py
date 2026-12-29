from fractions import Fraction
import functools
import json
import math
import sys


MAX_F32 = Fraction((1 << 24) - 1) * Fraction(1 << 104)
OVF_F32 = Fraction((1 << 25) - 1) * Fraction(1 << 103)
EPS_F32 = Fraction(1, 1 << 24)
DELTA_F32 = Fraction(1, 1 << 150)

MAX_F64 = Fraction((1 << 53) - 1) * Fraction(1 << 971)
OVF_F64 = Fraction((1 << 54) - 1) * Fraction(1 << 970)
EPS_F64 = Fraction(1, 1 << 53)
DELTA_F64 = Fraction(1, 1 << 1075)

CONST_REAL_OPS = {"pi", "e"}

UNARY_REAL_OPS = {
    "neg",
    "abs",
    "sqrt",
    "exp",
    "sin",
    "cos",
    "ln",
    "atan",
    "round_f32",
    "round_f64",
    "f32_sqrt",
    "f64_sqrt",
}

BINARY_REAL_OPS = {
    "add",
    "sub",
    "mul",
    "div",
    "min",
    "max",
    "f32_add",
    "f32_sub",
    "f32_mul",
    "f32_div",
    "f64_add",
    "f64_sub",
    "f64_mul",
    "f64_div",
}

CMP_OPS = {"le", "lt", "ge", "gt", "eq", "ne"}
BINARY_BOOL_OPS = {"and", "or", "implies"}
RESERVED_BUILTINS = ((UNARY_REAL_OPS | BINARY_REAL_OPS) - {"neg", "add", "sub", "mul", "div"}) | CONST_REAL_OPS

TRANS_BITS = 160
TRANS_SCALE = 1 << TRANS_BITS
LIP_THRESH = Fraction(1, 1 << 80)
ZERO_RAT = Fraction(0, 1)
ONE_RAT = Fraction(1, 1)
NEG_ONE_RAT = Fraction(-1, 1)
TWO_RAT = Fraction(2, 1)
HALF_RAT = Fraction(1, 2)
QUARTER_RAT = Fraction(1, 4)


def _widen_init_rat(q, bits, round_up):
    if q == 0 or q.denominator.bit_length() <= bits:
        return q
    num = q.numerator
    den = q.denominator
    if round_up:
        k = ((num << bits) + den - 1) // den
        return Fraction(k, 1 << bits)
    k = (num << bits) // den
    return Fraction(k, 1 << bits)


def _widen_init_iv(iv, bits):
    return (_widen_init_rat(iv[0], bits, False), _widen_init_rat(iv[1], bits, True))


def _atan_unit_frac_iv(q, terms):
    s = ZERO_RAT
    q2 = q * q
    q_pow = q
    for j in range(terms):
        term = Fraction(1, (2 * j + 1) * q_pow)
        s = s + term if (j % 2) == 0 else s - term
        q_pow *= q2
    rem = Fraction(1, (2 * terms + 1) * q_pow)
    return (s - rem, s + rem)


def _compute_pi_iv():
    a5 = _atan_unit_frac_iv(5, 38)
    a239 = _atan_unit_frac_iv(239, 13)
    lo = 16 * a5[0] - 4 * a239[1]
    hi = 16 * a5[1] - 4 * a239[0]
    out = _widen_init_iv((lo, hi), TRANS_BITS)
    assert out[0] < out[1] and (out[1] - out[0]) < LIP_THRESH
    return out


def _compute_e_iv():
    s = ONE_RAT
    fact = 1
    n_terms = 42
    for k in range(1, n_terms + 1):
        fact *= k
        s += Fraction(1, fact)
    rem = Fraction(1, fact * n_terms)
    out = _widen_init_iv((s, s + rem), TRANS_BITS)
    assert out[0] < out[1] and (out[1] - out[0]) < LIP_THRESH
    return out


def _compute_ln2_iv():
    s = ZERO_RAT
    p3 = 3
    n_terms = 54
    for j in range(n_terms + 1):
        s += Fraction(1, (2 * j + 1) * p3)
        p3 *= 9
    rem = Fraction(9, 4 * (2 * n_terms + 3) * p3)
    out = _widen_init_iv((2 * s, 2 * s + rem), TRANS_BITS)
    assert out[0] < out[1] and (out[1] - out[0]) < LIP_THRESH
    return out


PI_IV = _compute_pi_iv()
HALF_PI_IV = (PI_IV[0] / 2, PI_IV[1] / 2)
TWO_PI_IV = (2 * PI_IV[0], 2 * PI_IV[1])
NEG_PI_LO = -PI_IV[0]
QUARTER_PI_LO = PI_IV[0] / 4
NEG_QUARTER_PI_LO = -QUARTER_PI_LO
FIVE_PI_LO = 5 * PI_IV[0]
NEG_FIVE_PI_LO = -FIVE_PI_LO
E_IV = _compute_e_iv()
LN2_IV = _compute_ln2_iv()


def is_int(val):
    return isinstance(val, int) and not isinstance(val, bool)


def is_ident(s):
    if not isinstance(s, str) or not s or not s.isascii():
        return False
    c0 = s[0]
    if not (c0.isalpha() or c0 == "_"):
        return False
    return all(ch.isalnum() or ch == "_" for ch in s)


def parse_canonical_int(text):
    if not isinstance(text, str) or not text:
        return None
    neg = False
    body = text
    if body[0] == "-":
        neg = True
        body = body[1:]
    if not body or not all("0" <= ch <= "9" for ch in body):
        return None
    if len(body) > 1 and body[0] == "0":
        return None
    if neg and body == "0":
        return None
    val = int(body[:512])
    for start in range(512, len(body), 512):
        block = body[start : start + 512]
        val = val * 10 ** len(block) + int(block)
    return -val if neg else val


@functools.lru_cache(maxsize=8192)
def _parse_exact_rat_str(text):
    if not text:
        return None
    if "/" not in text:
        n = parse_canonical_int(text)
        if n is None:
            return None
        return Fraction(n, 1)
    parts = text.split("/")
    if len(parts) != 2:
        return None
    n = parse_canonical_int(parts[0])
    d = parse_canonical_int(parts[1])
    if n is None or d is None or d <= 1:
        return None
    if math.gcd(abs(n), d) != 1:
        return None
    return Fraction(n, d)


def parse_exact_rat(text):
    if not isinstance(text, str):
        return None
    return _parse_exact_rat_str(text)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    alo, ahi = a
    blo, bhi = b
    if (alo == 0 and ahi == 0) or (blo == 0 and bhi == 0):
        return (ZERO_RAT, ZERO_RAT)
    if alo == ahi and blo == bhi:
        p = alo * blo
        return (p, p)
    if alo >= 0:
        if blo >= 0:
            return (alo * blo, ahi * bhi)
        if bhi <= 0:
            return (ahi * blo, alo * bhi)
        return (ahi * blo, ahi * bhi)
    if ahi <= 0:
        if blo >= 0:
            return (alo * bhi, ahi * blo)
        if bhi <= 0:
            return (ahi * bhi, alo * blo)
        return (alo * bhi, alo * blo)
    if blo >= 0:
        return (alo * bhi, ahi * bhi)
    if bhi <= 0:
        return (ahi * blo, alo * blo)
    return (min(alo * bhi, ahi * blo), max(alo * blo, ahi * bhi))


def iv_div(a, b):
    if b[0] <= 0 <= b[1]:
        return None
    inv_b = (Fraction(1, 1) / b[1], Fraction(1, 1) / b[0])
    return iv_mul(a, inv_b)


def iv_abs(a):
    if a[0] >= 0:
        return a
    if a[1] <= 0:
        return (-a[1], -a[0])
    return (Fraction(0, 1), max(-a[0], a[1]))


def iv_min(a, b):
    return (min(a[0], b[0]), min(a[1], b[1]))


def iv_max(a, b):
    return (max(a[0], b[0]), max(a[1], b[1]))


def iv_pow(a, k):
    if k == 0:
        one = Fraction(1, 1)
        return (one, one)
    if k < 0:
        if a[0] <= 0 <= a[1]:
            return None
        pos = iv_pow(a, -k)
        if pos is None:
            return None
        one = Fraction(1, 1)
        return iv_div((one, one), pos)
    if k % 2 == 1:
        return (a[0] ** k, a[1] ** k)
    if a[0] >= 0:
        return (a[0] ** k, a[1] ** k)
    if a[1] <= 0:
        return (a[1] ** k, a[0] ** k)
    return (Fraction(0, 1), max((-a[0]) ** k, a[1] ** k))


def iv_sqrt(a, sqrt_bits):
    if a[0] < 0:
        return None
    den = 1 << sqrt_bits
    scale_shift = 2 * sqrt_bits
    if a[0] == 0:
        s_lo = Fraction(0, 1)
    else:
        m_lo = (a[0].numerator << scale_shift) // a[0].denominator
        k_lo = math.isqrt(m_lo)
        s_lo = Fraction(k_lo, den)
    if a[1] == 0:
        s_hi = Fraction(0, 1)
    else:
        scaled_hi = a[1].numerator << scale_shift
        m_hi = (scaled_hi + a[1].denominator - 1) // a[1].denominator
        k = math.isqrt(m_hi)
        k_hi = k if k * k >= m_hi else k + 1
        s_hi = Fraction(k_hi, den)
    if s_lo < 0 or s_lo * s_lo > a[0] or a[1] > s_hi * s_hi or s_lo > s_hi:
        return None
    return (s_lo, s_hi)


def widen_rat_bits(q, bits, round_up):
    if q == 0 or q.denominator.bit_length() <= bits:
        return q
    num = q.numerator
    den = q.denominator
    if abs(num) >= den:
        if round_up:
            k = ((num << bits) + den - 1) // den
            res = Fraction(k, 1 << bits)
            return res if q <= res else q
        k = (num << bits) // den
        res = Fraction(k, 1 << bits)
        return res if res <= q else q
    abs_n = abs(num)
    s = max(1, den.bit_length() - abs_n.bit_length())
    while (abs_n << s) < den:
        s += 1
    while s > 1 and (abs_n << (s - 1)) >= den:
        s -= 1
    shift = s + bits
    if round_up:
        k = ((num << shift) + den - 1) // den
        res = Fraction(k, 1 << shift)
        return res if q <= res else q
    k = (num << shift) // den
    res = Fraction(k, 1 << shift)
    return res if res <= q else q


def widen_iv_bits(iv, bits):
    return (widen_rat_bits(iv[0], bits, False), widen_rat_bits(iv[1], bits, True))


SIN_MAX_IVS = tuple(iv_mul((Fraction(4 * m + 1, 1), Fraction(4 * m + 1, 1)), HALF_PI_IV) for m in range(-2, 3))
SIN_MIN_IVS = tuple(iv_mul((Fraction(4 * m - 1, 1), Fraction(4 * m - 1, 1)), HALF_PI_IV) for m in range(-2, 3))
COS_MAX_IVS = tuple(iv_mul((Fraction(2 * m, 1), Fraction(2 * m, 1)), PI_IV) for m in range(-2, 3))
COS_MIN_IVS = tuple(iv_mul((Fraction(2 * m + 1, 1), Fraction(2 * m + 1, 1)), PI_IV) for m in range(-2, 3))


def _exp_point(x):
    if x == 0:
        return (ONE_RAT, ONE_RAT)
    u = x
    k = 0
    while abs(u) > HALF_RAT:
        u = u * HALF_RAT
        k += 1
    u_abs = abs(u)
    v_lo = (u_abs.numerator << TRANS_BITS) // u_abs.denominator
    v_hi = ((u_abs.numerator << TRANS_BITS) + u_abs.denominator - 1) // u_abs.denominator
    t_lo = TRANS_SCALE
    t_hi = TRANS_SCALE
    sum_lo = TRANS_SCALE
    sum_hi = TRANS_SCALE
    u_neg = u < 0
    n_deg = 34
    for m in range(1, n_deg + 1):
        t_lo = ((t_lo * v_lo) >> TRANS_BITS) // m
        t_hi = -(((-(t_hi * v_hi)) >> TRANS_BITS) // m)
        if not u_neg or (m % 2) == 0:
            sum_lo += t_lo
            sum_hi += t_hi
        else:
            sum_lo -= t_hi
            sum_hi -= t_lo
    rem_base = -(((-(t_hi * v_hi)) >> TRANS_BITS) // (n_deg + 1))
    if not u_neg:
        sum_hi += 2 * rem_base
    else:
        sum_lo -= rem_base
        sum_hi += rem_base
    if sum_lo < 0:
        sum_lo = 0
    cur = (Fraction(sum_lo, TRANS_SCALE), Fraction(sum_hi, TRANS_SCALE))
    for _ in range(k):
        cur = widen_iv_bits(iv_mul(cur, cur), TRANS_BITS)
    if cur[0] < 0 or cur[0] > cur[1]:
        return None
    return cur


def iv_exp(a):
    if a[0] < -1000 or a[1] > 1000:
        return None
    if a[0] == a[1]:
        return _exp_point(a[0])
    rlo = _exp_point(a[0])
    if rlo is None:
        return None
    rhi = _exp_point(a[1])
    if rhi is None or rlo[0] > rhi[1]:
        return None
    return (rlo[0], rhi[1])


def _ln_point(x):
    if x <= 0:
        return None
    if x == 1:
        return (ZERO_RAT, ZERO_RAT)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    m = x * Fraction(1, 1 << k) if k >= 0 else x * Fraction(1 << (-k), 1)
    q3_4 = Fraction(3, 4)
    q3_2 = Fraction(3, 2)
    while m < q3_4:
        m *= 2
        k -= 1
    while m > q3_2:
        m *= HALF_RAT
        k += 1
    u = (m - 1) / (m + 1)
    if u == 0:
        ln_m = (ZERO_RAT, ZERO_RAT)
    else:
        v = abs(u)
        v_lo = (v.numerator << TRANS_BITS) // v.denominator
        v_hi = ((v.numerator << TRANS_BITS) + v.denominator - 1) // v.denominator
        w_lo = (v_lo * v_lo) >> TRANS_BITS
        w_hi = -((-(v_hi * v_hi)) >> TRANS_BITS)
        if w_hi >= TRANS_SCALE:
            return None
        p_lo = v_lo
        p_hi = v_hi
        sum_lo = p_lo
        sum_hi = p_hi
        n_deg = 36
        for j in range(1, n_deg + 1):
            p_lo = (p_lo * w_lo) >> TRANS_BITS
            p_hi = -((-(p_hi * w_hi)) >> TRANS_BITS)
            odd = 2 * j + 1
            sum_lo += p_lo // odd
            sum_hi += (p_hi + odd - 1) // odd
        p_rem = -((-(p_hi * w_hi)) >> TRANS_BITS)
        rem_den = (2 * n_deg + 3) * (TRANS_SCALE - w_hi)
        rem_hi = ((p_rem << TRANS_BITS) + rem_den - 1) // rem_den
        pos_iv = (Fraction(2 * sum_lo, TRANS_SCALE), Fraction(2 * (sum_hi + rem_hi), TRANS_SCALE))
        ln_m = iv_neg(pos_iv) if u < 0 else pos_iv
    out = ln_m if k == 0 else iv_add(ln_m, iv_mul((Fraction(k, 1), Fraction(k, 1)), LN2_IV))
    if out[0] > out[1]:
        return None
    return out


def iv_ln(a):
    if a[0] <= 0:
        return None
    if a[0] == a[1]:
        return _ln_point(a[0])
    rlo = _ln_point(a[0])
    if rlo is None:
        return None
    rhi = _ln_point(a[1])
    if rhi is None or rlo[0] > rhi[1]:
        return None
    return (rlo[0], rhi[1])


def _sincos_taylor_pos(u):
    if u == 0:
        return ((ZERO_RAT, ZERO_RAT), (ONE_RAT, ONE_RAT))
    u_lo = (u.numerator << TRANS_BITS) // u.denominator
    u_hi = ((u.numerator << TRANS_BITS) + u.denominator - 1) // u.denominator
    u2_lo = (u_lo * u_lo) >> TRANS_BITS
    u2_hi = -((-(u_hi * u_hi)) >> TRANS_BITS)

    ts_lo = u_lo
    ts_hi = u_hi
    ss_lo = u_lo
    ss_hi = u_hi

    tc_lo = TRANS_SCALE
    tc_hi = TRANS_SCALE
    sc_lo = TRANS_SCALE
    sc_hi = TRANS_SCALE

    n_deg = 23
    for j in range(1, n_deg + 1):
        dc = (2 * j - 1) * (2 * j)
        tc_lo = ((tc_lo * u2_lo) >> TRANS_BITS) // dc
        tc_hi = -(((-(tc_hi * u2_hi)) >> TRANS_BITS) // dc)
        if (j & 1) == 1:
            sc_lo -= tc_hi
            sc_hi -= tc_lo
        else:
            sc_lo += tc_lo
            sc_hi += tc_hi
        if j < n_deg:
            ds = (2 * j) * (2 * j + 1)
            ts_lo = ((ts_lo * u2_lo) >> TRANS_BITS) // ds
            ts_hi = -(((-(ts_hi * u2_hi)) >> TRANS_BITS) // ds)
            if (j & 1) == 1:
                ss_lo -= ts_hi
                ss_hi -= ts_lo
            else:
                ss_lo += ts_lo
                ss_hi += ts_hi

    rem_s = -(((-(ts_hi * u2_hi)) >> TRANS_BITS) // ((2 * n_deg) * (2 * n_deg + 1)))
    rem_c = -(((-(tc_hi * u2_hi)) >> TRANS_BITS) // ((2 * n_deg + 1) * (2 * n_deg + 2)))
    sin_iv = (
        ZERO_RAT if ss_lo <= rem_s else Fraction(ss_lo - rem_s, TRANS_SCALE),
        ONE_RAT if ss_hi + rem_s >= TRANS_SCALE else Fraction(ss_hi + rem_s, TRANS_SCALE),
    )
    cos_iv = (
        ZERO_RAT if sc_lo <= rem_c else Fraction(sc_lo - rem_c, TRANS_SCALE),
        ONE_RAT if sc_hi + rem_c >= TRANS_SCALE else Fraction(sc_hi + rem_c, TRANS_SCALE),
    )
    return (sin_iv, cos_iv)


def _sincos_taylor_signed(t):
    if t == 0:
        return ((ZERO_RAT, ZERO_RAT), (ONE_RAT, ONE_RAT))
    if t < 0:
        s_iv, c_iv = _sincos_taylor_pos(-t)
        return ((-s_iv[1], -s_iv[0]), c_iv)
    return _sincos_taylor_pos(t)


def _sin_taylor_iv(t_iv):
    if t_iv[0] == t_iv[1]:
        return _sincos_taylor_signed(t_iv[0])[0]
    delta = t_iv[1] - t_iv[0]
    if delta <= LIP_THRESH:
        base = _sincos_taylor_signed(t_iv[0])[0]
        return (base[0] - delta, base[1] + delta)
    return (_sincos_taylor_signed(t_iv[0])[0][0], _sincos_taylor_signed(t_iv[1])[0][1])


def _cos_taylor_iv(t_iv):
    if t_iv[0] == t_iv[1]:
        return _sincos_taylor_signed(t_iv[0])[1]
    delta = t_iv[1] - t_iv[0]
    if delta <= LIP_THRESH:
        base = _sincos_taylor_signed(t_iv[0])[1]
        return (base[0] - delta, base[1] + delta)
    abs_t = iv_abs(t_iv)
    if abs_t[0] == abs_t[1]:
        return _sincos_taylor_pos(abs_t[0])[1]
    return (_sincos_taylor_pos(abs_t[1])[1][0], _sincos_taylor_pos(abs_t[0])[1][1])


@functools.lru_cache(maxsize=4096)
def _sincos_point_reduced(r_pt):
    if r_pt == 0:
        return ((ZERO_RAT, ZERO_RAT), (ONE_RAT, ONE_RAT))
    if NEG_QUARTER_PI_LO < r_pt < QUARTER_PI_LO:
        q = 0
        t_iv = (r_pt, r_pt)
    else:
        qq = (4 * r_pt + PI_IV[0]) / TWO_PI_IV[0]
        q = qq.numerator // qq.denominator
        if q == 0:
            t_iv = (r_pt, r_pt)
        else:
            qf = Fraction(q, 1)
            t_iv = (r_pt - qf * HALF_PI_IV[1], r_pt - qf * HALF_PI_IV[0]) if q > 0 else (r_pt - qf * HALF_PI_IV[0], r_pt - qf * HALF_PI_IV[1])
        if abs(t_iv[0]) > HALF_PI_IV[0] or abs(t_iv[1]) > HALF_PI_IV[0]:
            full = (NEG_ONE_RAT, ONE_RAT)
            return (full, full)
    if t_iv[0] == t_iv[1]:
        s_t, c_t = _sincos_taylor_signed(t_iv[0])
    else:
        delta = t_iv[1] - t_iv[0]
        if delta <= LIP_THRESH:
            bs, bc = _sincos_taylor_signed(t_iv[0])
            s_t = (bs[0] - delta, bs[1] + delta)
            c_t = (bc[0] - delta, bc[1] + delta)
        else:
            s_t = _sin_taylor_iv(t_iv)
            c_t = _cos_taylor_iv(t_iv)
    rem4 = q & 3
    if rem4 == 0:
        raw_s, raw_c = s_t, c_t
    elif rem4 == 1:
        raw_s, raw_c = c_t, (-s_t[1], -s_t[0])
    elif rem4 == 2:
        raw_s, raw_c = (-s_t[1], -s_t[0]), (-c_t[1], -c_t[0])
    else:
        raw_s, raw_c = (-c_t[1], -c_t[0]), s_t
    out_s = (max(NEG_ONE_RAT, raw_s[0]), min(ONE_RAT, raw_s[1]))
    out_c = (max(NEG_ONE_RAT, raw_c[0]), min(ONE_RAT, raw_c[1]))
    return (out_s, out_c)


@functools.lru_cache(maxsize=1024)
def _iv_sincos(a):
    alo, ahi = a
    if alo == 0 and ahi == 0:
        return ((ZERO_RAT, ZERO_RAT), (ONE_RAT, ONE_RAT))
    if alo == ahi:
        return _sincos_point_reduced(alo)
    full = (NEG_ONE_RAT, ONE_RAT)
    if ahi - alo >= TWO_PI_IV[0]:
        return (full, full)
    if alo < NEG_PI_LO or ahi >= PI_IV[0]:
        mid = (alo + ahi) * HALF_RAT
        qk = (mid + PI_IV[0]) / TWO_PI_IV[0]
        k = qk.numerator // qk.denominator
        red = a if k == 0 else iv_sub(a, iv_mul((Fraction(k, 1), Fraction(k, 1)), TWO_PI_IV))
    else:
        red = a
    rlo, rhi = red
    if rhi - rlo >= TWO_PI_IV[0] or rlo <= NEG_FIVE_PI_LO or rhi >= FIVE_PI_LO:
        return (full, full)
    s_max = any(m_iv[0] <= rhi and rlo <= m_iv[1] for m_iv in SIN_MAX_IVS)
    s_min = any(m_iv[0] <= rhi and rlo <= m_iv[1] for m_iv in SIN_MIN_IVS)
    c_max = any(m_iv[0] <= rhi and rlo <= m_iv[1] for m_iv in COS_MAX_IVS)
    c_min = any(m_iv[0] <= rhi and rlo <= m_iv[1] for m_iv in COS_MIN_IVS)
    slo_pt, clo_pt = _sincos_point_reduced(rlo)
    shi_pt, chi_pt = (slo_pt, clo_pt) if rlo == rhi else _sincos_point_reduced(rhi)

    if s_min and s_max:
        out_s = full
    else:
        os_lo = NEG_ONE_RAT if s_min else max(NEG_ONE_RAT, min(slo_pt[0], shi_pt[0]))
        os_hi = ONE_RAT if s_max else min(ONE_RAT, max(slo_pt[1], shi_pt[1]))
        out_s = full if os_lo > os_hi else (os_lo, os_hi)

    if c_min and c_max:
        out_c = full
    else:
        oc_lo = NEG_ONE_RAT if c_min else max(NEG_ONE_RAT, min(clo_pt[0], chi_pt[0]))
        oc_hi = ONE_RAT if c_max else min(ONE_RAT, max(clo_pt[1], chi_pt[1]))
        out_c = full if oc_lo > oc_hi else (oc_lo, oc_hi)

    return (out_s, out_c)


def iv_sin(a):
    return _iv_sincos(a)[0]


def iv_cos(a):
    return _iv_sincos(a)[1]


def _atan_taylor_pos(u):
    if u == 0:
        return (ZERO_RAT, ZERO_RAT)
    u_lo = (u.numerator << TRANS_BITS) // u.denominator
    u_hi = ((u.numerator << TRANS_BITS) + u.denominator - 1) // u.denominator
    u2_lo = (u_lo * u_lo) >> TRANS_BITS
    u2_hi = -((-(u_hi * u_hi)) >> TRANS_BITS)
    p_lo = u_lo
    p_hi = u_hi
    s_lo = u_lo
    s_hi = u_hi
    n_deg = 40
    for j in range(1, n_deg + 1):
        p_lo = (p_lo * u2_lo) >> TRANS_BITS
        p_hi = -((-(p_hi * u2_hi)) >> TRANS_BITS)
        odd = 2 * j + 1
        t_lo = p_lo // odd
        t_hi = (p_hi + odd - 1) // odd
        if (j & 1) == 1:
            s_lo -= t_hi
            s_hi -= t_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
    p_rem = -((-(p_hi * u2_hi)) >> TRANS_BITS)
    odd_rem = 2 * n_deg + 3
    rem = (p_rem + odd_rem - 1) // odd_rem
    lo = ZERO_RAT if s_lo <= rem else Fraction(s_lo - rem, TRANS_SCALE)
    hi = Fraction(s_hi + rem, TRANS_SCALE)
    return (lo, hi)


def _atan_pos_le1(x):
    u_iv = (x, x)
    scale = 1
    one_iv = (ONE_RAT, ONE_RAT)
    while u_iv[1] > QUARTER_RAT:
        sq = iv_pow(u_iv, 2)
        if sq is None:
            return None
        s_iv = iv_sqrt(iv_add(one_iv, sq), TRANS_BITS)
        if s_iv is None:
            return None
        q_iv = iv_div(u_iv, iv_add(one_iv, s_iv))
        if q_iv is None:
            return None
        u_iv = widen_iv_bits(q_iv, TRANS_BITS)
        scale *= 2
    if u_iv[0] == u_iv[1]:
        base_iv = _atan_taylor_pos(u_iv[0])
    else:
        delta = u_iv[1] - u_iv[0]
        if delta <= LIP_THRESH:
            alo = _atan_taylor_pos(u_iv[0])
            base_iv = (max(ZERO_RAT, alo[0] - delta), alo[1] + delta)
        else:
            alo = _atan_taylor_pos(u_iv[0])
            ahi = _atan_taylor_pos(u_iv[1])
            base_iv = (alo[0], ahi[1])
    sf = Fraction(scale, 1)
    scaled = (sf * base_iv[0], sf * base_iv[1])
    return (scaled[0], min(HALF_PI_IV[1], scaled[1]))


def _atan_point(x):
    if x == 0:
        z = Fraction(0, 1)
        return (z, z)
    if x < 0:
        pos = _atan_point(-x)
        return None if pos is None else iv_neg(pos)
    if x > 1:
        sub = _atan_pos_le1(Fraction(1, 1) / x)
        if sub is None:
            return None
        diff = iv_sub(HALF_PI_IV, sub)
        return (max(Fraction(0, 1), diff[0]), min(HALF_PI_IV[1], diff[1]))
    return _atan_pos_le1(x)


def iv_atan(a):
    if a[0] == a[1]:
        return _atan_point(a[0])
    rlo = _atan_point(a[0])
    if rlo is None:
        return None
    rhi = _atan_point(a[1])
    if rhi is None or rlo[0] > rhi[1]:
        return None
    return (max(-HALF_PI_IV[1], rlo[0]), min(HALF_PI_IV[1], rhi[1]))


def iv_mag(a):
    return max(abs(a[0]), abs(a[1]))


def iv_mig(a):
    if a[0] >= 0:
        return a[0]
    if a[1] <= 0:
        return -a[1]
    return Fraction(0, 1)


def round_ieee(a, ovf_thresh, max_finite, eps, delta):
    if a[0] == 0 and a[1] == 0:
        return (ZERO_RAT, ZERO_RAT)
    if a[0] <= -ovf_thresh or a[1] >= ovf_thresh:
        return None
    mag = max(abs(a[0]), abs(a[1]))
    err = max(eps * mag, delta)
    nlo = max(a[0] - err, -max_finite)
    nhi = min(a[1] + err, max_finite)
    return (nlo, nhi)


def round_f32(a):
    return round_ieee(a, OVF_F32, MAX_F32, EPS_F32, DELTA_F32)


def round_f64(a):
    return round_ieee(a, OVF_F64, MAX_F64, EPS_F64, DELTA_F64)


def typecheck_expr(expr, type_env, defs_map):
    if not isinstance(expr, dict):
        return None, "expression node must be a JSON object"
    op = expr.get("op")
    if not isinstance(op, str):
        return None, "expression missing string 'op'"
    if op == "rat":
        q = parse_exact_rat(expr.get("val"))
        if q is None:
            return None, f"invalid canonical rational literal '{expr.get('val')}'"
        return "Real", ""
    if op in CONST_REAL_OPS:
        return "Real", ""
    if op == "bool":
        v = expr.get("val")
        if not isinstance(v, bool):
            return None, "boolean literal 'val' must be true or false"
        return "Bool", ""
    if op == "var":
        nm = expr.get("name")
        if not is_ident(nm) or nm not in type_env:
            return None, f"unbound variable '{nm}'"
        return type_env[nm], ""
    if op == "let":
        nm = expr.get("name")
        if not is_ident(nm):
            return None, f"invalid let variable '{nm}'"
        vty, err = typecheck_expr(expr.get("val"), type_env, defs_map)
        if vty is None:
            return None, err
        if "type" in expr:
            ann_ty = expr.get("type")
            if ann_ty not in ("Real", "Bool"):
                return None, f"invalid let type annotation '{ann_ty}'"
            if vty != ann_ty:
                return None, f"let variable '{nm}' annotated as {ann_ty}, got {vty}"
        ext = dict(type_env)
        ext[nm] = vty
        return typecheck_expr(expr.get("body"), ext, defs_map)
    if op == "pow":
        exp = expr.get("exp")
        if not is_int(exp) or exp < -4096 or exp > 4096:
            return None, f"invalid power exponent '{exp}'"
        bty, err = typecheck_expr(expr.get("base"), type_env, defs_map)
        if bty is None:
            return None, err
        if bty != "Real":
            return None, "pow base must be Real"
        return "Real", ""
    if op in UNARY_REAL_OPS:
        aty, err = typecheck_expr(expr.get("arg"), type_env, defs_map)
        if aty is None:
            return None, err
        if aty != "Real":
            return None, f"'{op}' operand must be Real"
        return "Real", ""
    if op in BINARY_REAL_OPS:
        lty, err = typecheck_expr(expr.get("lhs"), type_env, defs_map)
        if lty is None:
            return None, err
        rty, err = typecheck_expr(expr.get("rhs"), type_env, defs_map)
        if rty is None:
            return None, err
        if lty != "Real" or rty != "Real":
            return None, f"'{op}' operands must be Real"
        return "Real", ""
    if op in CMP_OPS:
        lty, err = typecheck_expr(expr.get("lhs"), type_env, defs_map)
        if lty is None:
            return None, err
        rty, err = typecheck_expr(expr.get("rhs"), type_env, defs_map)
        if rty is None:
            return None, err
        if lty != "Real" or rty != "Real":
            return None, f"comparison '{op}' operands must be Real"
        return "Bool", ""
    if op == "not":
        aty, err = typecheck_expr(expr.get("arg"), type_env, defs_map)
        if aty is None:
            return None, err
        if aty != "Bool":
            return None, "'not' operand must be Bool"
        return "Bool", ""
    if op in BINARY_BOOL_OPS:
        lty, err = typecheck_expr(expr.get("lhs"), type_env, defs_map)
        if lty is None:
            return None, err
        rty, err = typecheck_expr(expr.get("rhs"), type_env, defs_map)
        if rty is None:
            return None, err
        if lty != "Bool" or rty != "Bool":
            return None, f"logical '{op}' operands must be Bool"
        return "Bool", ""
    if op == "ite":
        cty, err = typecheck_expr(expr.get("cond"), type_env, defs_map)
        if cty is None:
            return None, err
        if cty != "Bool":
            return None, "'ite' condition must be Bool"
        tty, err = typecheck_expr(expr.get("then"), type_env, defs_map)
        if tty is None:
            return None, err
        ety, err = typecheck_expr(expr.get("else"), type_env, defs_map)
        if ety is None:
            return None, err
        if tty != ety:
            return None, "'ite' branches must have identical types"
        return tty, ""
    if op == "call":
        fnm = expr.get("name")
        args = expr.get("args")
        if not is_ident(fnm) or fnm not in defs_map or not isinstance(args, list):
            return None, f"invalid call to '{fnm}'"
        d = defs_map[fnm]
        params = d["params"]
        if len(args) != len(params):
            return None, f"arity mismatch in call to '{fnm}'"
        for arg_e, pm in zip(args, params):
            aty, err = typecheck_expr(arg_e, type_env, defs_map)
            if aty is None:
                return None, err
            if aty != pm["type"]:
                return None, f"argument type mismatch in call to '{fnm}'"
        return d["ret_type"], ""
    return None, f"unknown expression op '{op}'"


def collect_callees(expr, out):
    op = expr["op"]
    if op in ("rat", "bool", "var") or op in CONST_REAL_OPS:
        return
    if op == "pow":
        collect_callees(expr["base"], out)
        return
    if op in UNARY_REAL_OPS or op == "not":
        collect_callees(expr["arg"], out)
        return
    if op == "let":
        collect_callees(expr["val"], out)
        collect_callees(expr["body"], out)
        return
    if op in BINARY_REAL_OPS or op in CMP_OPS or op in BINARY_BOOL_OPS:
        collect_callees(expr["lhs"], out)
        collect_callees(expr["rhs"], out)
        return
    if op == "ite":
        collect_callees(expr["cond"], out)
        collect_callees(expr["then"], out)
        collect_callees(expr["else"], out)
        return
    if op == "call":
        out.append(expr["name"])
        for a in expr["args"]:
            collect_callees(a, out)


def validate_defs(defs_raw):
    if not isinstance(defs_raw, list):
        return None, "missing or non-list 'defs' in certificate JSON"
    defs_map = {}
    for d in defs_raw:
        if not isinstance(d, dict):
            return None, "def entry must be an object"
        nm = d.get("name")
        if not is_ident(nm) or nm in RESERVED_BUILTINS:
            return None, f"invalid def name '{nm}'"
        if nm in defs_map:
            return None, f"duplicate def name '{nm}'"
        params = d.get("params")
        ret_ty = d.get("ret_type")
        body = d.get("body")
        if not isinstance(params, list) or ret_ty not in ("Real", "Bool"):
            return None, f"invalid signature on def '{nm}'"
        seen_p = set()
        norm_params = []
        for pm in params:
            if not isinstance(pm, dict):
                return None, f"invalid param in def '{nm}'"
            pnm = pm.get("name")
            pty = pm.get("type")
            if not is_ident(pnm) or pnm in seen_p or pty not in ("Real", "Bool"):
                return None, f"invalid or duplicate param '{pnm}' in def '{nm}'"
            seen_p.add(pnm)
            norm_params.append({"name": pnm, "type": pty})
        defs_map[nm] = {
            "name": nm,
            "params": norm_params,
            "ret_type": ret_ty,
            "body": body,
        }
    for nm, d in defs_map.items():
        tenv = {pm["name"]: pm["type"] for pm in d["params"]}
        bty, err = typecheck_expr(d["body"], tenv, defs_map)
        if bty is None:
            return None, f"in def '{nm}': {err}"
        if bty != d["ret_type"]:
            return None, f"def '{nm}' body has type {bty}, expected {d['ret_type']}"
    state = {nm: 0 for nm in defs_map}

    def dfs(nm):
        st = state[nm]
        if st == 1:
            return False
        if st == 2:
            return True
        state[nm] = 1
        callees = []
        collect_callees(defs_map[nm]["body"], callees)
        for c in callees:
            if not dfs(c):
                return False
        state[nm] = 2
        return True

    for nm in defs_map:
        if not dfs(nm):
            return None, f"cyclic def dependency involving '{nm}'"
    return defs_map, ""


NON_SMOOTH_AD = (False, None, None, None, None, None)
TWO_IV = (TWO_RAT, TWO_RAT)
ONE_IV = (ONE_RAT, ONE_RAT)


def _ad_same_ti(a):
    return a[4] == 0 and a[1] == a[2]


def ad_add(a, b):
    if not a[0] or not b[0]:
        return NON_SMOOTH_AD
    same = _ad_same_ti(a) and _ad_same_ti(b)
    ni = iv_add(a[2], b[2])
    nt = ni if same else iv_add(a[1], b[1])
    d2 = iv_add(a[5], b[5]) if (a[5] is not None and b[5] is not None) else None
    err = ZERO_RAT if same else a[4] + b[4]
    return (
        True,
        nt,
        ni,
        [iv_add(ga, gb) for ga, gb in zip(a[3], b[3])],
        err,
        d2,
    )


def ad_sub(a, b):
    if not a[0] or not b[0]:
        return NON_SMOOTH_AD
    same = _ad_same_ti(a) and _ad_same_ti(b)
    ni = iv_sub(a[2], b[2])
    nt = ni if same else iv_sub(a[1], b[1])
    d2 = iv_sub(a[5], b[5]) if (a[5] is not None and b[5] is not None) else None
    err = ZERO_RAT if same else a[4] + b[4]
    return (
        True,
        nt,
        ni,
        [iv_sub(ga, gb) for ga, gb in zip(a[3], b[3])],
        err,
        d2,
    )


def ad_mul(a, b):
    if not a[0] or not b[0]:
        return NON_SMOOTH_AD
    same = _ad_same_ti(a) and _ad_same_ti(b)
    ni = iv_mul(a[2], b[2])
    nt = ni if same else iv_mul(a[1], b[1])
    ng = [iv_add(iv_mul(a[2], gb), iv_mul(b[2], ga)) for ga, gb in zip(a[3], b[3])]
    err = ZERO_RAT if (a[4] == 0 and b[4] == 0) else a[4] * iv_mag(b[1]) + iv_mag(a[2]) * b[4]
    d2 = None
    if a[5] is not None and b[5] is not None and len(a[3]) == 1:
        d2 = iv_add(iv_add(iv_mul(a[2], b[5]), iv_mul(TWO_IV, iv_mul(a[3][0], b[3][0]))), iv_mul(b[2], a[5]))
    return (True, nt, ni, ng, err, d2)


def ad_div(a, b):
    if not a[0] or not b[0]:
        return NON_SMOOTH_AD
    same = _ad_same_ti(a) and _ad_same_ti(b)
    di = iv_div(a[2], b[2])
    if di is None:
        return NON_SMOOTH_AD
    dt = di if same else iv_div(a[1], b[1])
    vsq = iv_pow(b[2], 2)
    if dt is None or vsq is None:
        return NON_SMOOTH_AD
    ng = []
    for ga, gb in zip(a[3], b[3]):
        num = iv_sub(iv_mul(ga, b[2]), iv_mul(a[2], gb))
        qj = iv_div(num, vsq)
        if qj is None:
            return NON_SMOOTH_AD
        ng.append(qj)
    err = ZERO_RAT
    if a[4] != 0 or b[4] != 0:
        denom_mig = iv_mig(b[1]) * iv_mig(b[2])
        if denom_mig == 0:
            return NON_SMOOTH_AD
        err = (a[4] * iv_mag(b[2]) + iv_mag(a[2]) * b[4]) / denom_mig
    d2 = None
    if a[5] is not None and b[5] is not None and len(ng) == 1:
        num2 = iv_sub(iv_sub(a[5], iv_mul(TWO_IV, iv_mul(ng[0], b[3][0]))), iv_mul(di, b[5]))
        d2 = iv_div(num2, b[2])
    return (True, dt, di, ng, err, d2)


def ad_sqrt(a, sqrt_bits):
    if not a[0] or a[1][0] <= 0 or a[2][0] <= 0:
        return NON_SMOOTH_AD
    same = _ad_same_ti(a)
    si = iv_sqrt(a[2], sqrt_bits)
    if si is None or si[0] <= 0:
        return NON_SMOOTH_AD
    st = si if same else iv_sqrt(a[1], sqrt_bits)
    if st is None or st[0] <= 0:
        return NON_SMOOTH_AD
    denom = iv_mul(TWO_IV, si)
    ng = []
    for ga in a[3]:
        qj = iv_div(ga, denom)
        if qj is None:
            return NON_SMOOTH_AD
        ng.append(qj)
    err = ZERO_RAT
    if a[4] != 0:
        err = a[4] / (st[0] + si[0])
    d2 = None
    if a[5] is not None and len(ng) == 1:
        s1_sq = iv_pow(ng[0], 2)
        if s1_sq is not None:
            d2 = iv_div(iv_sub(a[5], iv_mul(TWO_IV, s1_sq)), denom)
    return (True, st, si, ng, err, d2)


def ad_exp(a):
    if not a[0]:
        return NON_SMOOTH_AD
    same = _ad_same_ti(a)
    ei = iv_exp(a[2])
    if ei is None:
        return NON_SMOOTH_AD
    et = ei if same else iv_exp(a[1])
    if et is None:
        return NON_SMOOTH_AD
    ng = [iv_mul(ei, ga) for ga in a[3]]
    err = ZERO_RAT if a[4] == 0 else max(et[1], ei[1]) * a[4]
    d2 = None
    if a[5] is not None and len(a[3]) == 1:
        u1_sq = iv_pow(a[3][0], 2)
        if u1_sq is not None:
            d2 = iv_mul(ei, iv_add(u1_sq, a[5]))
    return (True, et, ei, ng, err, d2)


def ad_ln(a):
    if not a[0] or a[1][0] <= 0 or a[2][0] <= 0:
        return NON_SMOOTH_AD
    same = _ad_same_ti(a)
    li = iv_ln(a[2])
    if li is None:
        return NON_SMOOTH_AD
    lt = li if same else iv_ln(a[1])
    if lt is None:
        return NON_SMOOTH_AD
    ng = []
    for ga in a[3]:
        qj = iv_div(ga, a[2])
        if qj is None:
            return NON_SMOOTH_AD
        ng.append(qj)
    err = ZERO_RAT if a[4] == 0 else a[4] / min(a[1][0], a[2][0])
    d2 = None
    if a[5] is not None and len(ng) == 1:
        u2_div = iv_div(a[5], a[2])
        q1_sq = iv_pow(ng[0], 2)
        if u2_div is not None and q1_sq is not None:
            d2 = iv_sub(u2_div, q1_sq)
    return (True, lt, li, ng, err, d2)


def ad_sin(a):
    if not a[0]:
        return NON_SMOOTH_AD
    same = _ad_same_ti(a)
    si, ci = _iv_sincos(a[2])
    st = si if same else iv_sin(a[1])
    if st is None or si is None or ci is None:
        return NON_SMOOTH_AD
    ng = [iv_mul(ci, ga) for ga in a[3]]
    d2 = None
    if a[5] is not None and len(a[3]) == 1:
        u1_sq = iv_pow(a[3][0], 2)
        if u1_sq is not None:
            d2 = iv_sub(iv_mul(ci, a[5]), iv_mul(si, u1_sq))
    return (True, st, si, ng, a[4], d2)


def ad_cos(a):
    if not a[0]:
        return NON_SMOOTH_AD
    same = _ad_same_ti(a)
    si, ci = _iv_sincos(a[2])
    ct = ci if same else iv_cos(a[1])
    if ct is None or ci is None or si is None:
        return NON_SMOOTH_AD
    nsi = iv_neg(si)
    ng = [iv_mul(nsi, ga) for ga in a[3]]
    d2 = None
    if a[5] is not None and len(a[3]) == 1:
        u1_sq = iv_pow(a[3][0], 2)
        if u1_sq is not None:
            d2 = iv_sub(iv_mul(nsi, a[5]), iv_mul(ci, u1_sq))
    return (True, ct, ci, ng, a[4], d2)


def ad_atan(a):
    if not a[0]:
        return NON_SMOOTH_AD
    same = _ad_same_ti(a)
    ai = iv_atan(a[2])
    if ai is None:
        return NON_SMOOTH_AD
    at = ai if same else iv_atan(a[1])
    usq = iv_pow(a[2], 2)
    if at is None or usq is None:
        return NON_SMOOTH_AD
    denom = iv_add(ONE_IV, usq)
    ng = []
    for ga in a[3]:
        qj = iv_div(ga, denom)
        if qj is None:
            return NON_SMOOTH_AD
        ng.append(qj)
    d2 = None
    if a[5] is not None and len(ng) == 1:
        prod = iv_mul(TWO_IV, iv_mul(a[2], iv_mul(ng[0], a[3][0])))
        d2 = iv_div(iv_sub(a[5], prod), denom)
    return (True, at, ai, ng, a[4], d2)


def ad_round_ieee(a, ovf_thresh, max_finite, eps, delta):
    if not a[0]:
        return NON_SMOOTH_AD
    if a[1][0] == 0 and a[1][1] == 0:
        return (True, (ZERO_RAT, ZERO_RAT), a[2], a[3], a[4], a[5])
    rt = round_ieee(a[1], ovf_thresh, max_finite, eps, delta)
    if rt is None:
        return NON_SMOOTH_AD
    err = a[4] + max(eps * iv_mag(a[1]), delta)
    return (True, rt, a[2], a[3], err, a[5])


def eval_ad(expr, ad_env, defs_map, nvars, sqrt_bits, want_d2=True):
    zero = ZERO_RAT
    zd2 = (zero, zero) if (want_d2 and nvars == 1) else None
    if expr is None:
        return (True, (zero, zero), (zero, zero), [(zero, zero) for _ in range(nvars)], zero, zd2)
    op = expr["op"]
    one = ONE_RAT
    if op == "rat":
        q = parse_exact_rat(expr["val"])
        return (True, (q, q), (q, q), [(zero, zero) for _ in range(nvars)], zero, zd2)
    if op == "pi":
        return (True, PI_IV, PI_IV, [(zero, zero) for _ in range(nvars)], zero, zd2)
    if op == "e":
        return (True, E_IV, E_IV, [(zero, zero) for _ in range(nvars)], zero, zd2)
    if op == "var":
        nm = expr["name"]
        if nm not in ad_env:
            return NON_SMOOTH_AD
        return ad_env[nm]
    if op == "let":
        vad = eval_ad(expr["val"], ad_env, defs_map, nvars, sqrt_bits, want_d2)
        if not vad[0]:
            return NON_SMOOTH_AD
        nm = expr["name"]
        had_prev = nm in ad_env
        prev = ad_env.get(nm)
        ad_env[nm] = vad
        try:
            return eval_ad(expr["body"], ad_env, defs_map, nvars, sqrt_bits, want_d2)
        finally:
            if had_prev:
                ad_env[nm] = prev
            else:
                del ad_env[nm]
    if op == "call":
        d = defs_map[expr["name"]]
        if d["ret_type"] != "Real":
            return NON_SMOOTH_AD
        cenv = {}
        for arg_e, pm in zip(expr["args"], d["params"]):
            if pm["type"] != "Real":
                return NON_SMOOTH_AD
            aad = eval_ad(arg_e, ad_env, defs_map, nvars, sqrt_bits, want_d2)
            if not aad[0]:
                return NON_SMOOTH_AD
            cenv[pm["name"]] = aad
        return eval_ad(d["body"], cenv, defs_map, nvars, sqrt_bits, want_d2)
    if op == "neg":
        ua = eval_ad(expr["arg"], ad_env, defs_map, nvars, sqrt_bits, want_d2)
        if not ua[0]:
            return NON_SMOOTH_AD
        nd2 = None if ua[5] is None else iv_neg(ua[5])
        ni = iv_neg(ua[2])
        nt = ni if _ad_same_ti(ua) else iv_neg(ua[1])
        return (True, nt, ni, [iv_neg(g) for g in ua[3]], ua[4], nd2)
    if op == "add":
        return ad_add(
            eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
            eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
        )
    if op == "sub":
        return ad_sub(
            eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
            eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
        )
    if op == "mul":
        return ad_mul(
            eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
            eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
        )
    if op == "div":
        return ad_div(
            eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
            eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
        )
    if op == "pow":
        k = expr["exp"]
        if k == 0:
            return (True, (one, one), (one, one), [(zero, zero) for _ in range(nvars)], zero, zd2)
        ua = eval_ad(expr["base"], ad_env, defs_map, nvars, sqrt_bits, want_d2)
        if not ua[0]:
            return NON_SMOOTH_AD
        if k == 1:
            return ua
        same = _ad_same_ti(ua)
        pi = iv_pow(ua[2], k)
        pm1 = iv_pow(ua[2], k - 1)
        if pi is None or pm1 is None:
            return NON_SMOOTH_AD
        pt = pi if same else iv_pow(ua[1], k)
        if pt is None:
            return NON_SMOOTH_AD
        err = zero
        if ua[4] != 0:
            hull = (min(ua[1][0], ua[2][0]), max(ua[1][1], ua[2][1]))
            hpm1 = iv_pow(hull, k - 1)
            if hpm1 is None:
                return NON_SMOOTH_AD
            err = Fraction(abs(k), 1) * iv_mag(hpm1) * ua[4]
        kf = Fraction(k, 1)
        factor = iv_mul((kf, kf), pm1)
        d2 = None
        if ua[5] is not None and len(ua[3]) == 1:
            u1_sq = iv_pow(ua[3][0], 2)
            if u1_sq is not None:
                if k == 2:
                    d2 = iv_add(iv_mul(TWO_IV, u1_sq), iv_mul(factor, ua[5]))
                else:
                    pm2 = iv_pow(ua[2], k - 2)
                    if pm2 is not None:
                        kk1 = Fraction(k * (k - 1), 1)
                        d2 = iv_add(iv_mul((kk1, kk1), iv_mul(pm2, u1_sq)), iv_mul(factor, ua[5]))
        return (True, pt, pi, [iv_mul(factor, ga) for ga in ua[3]], err, d2)
    if op == "sqrt":
        return ad_sqrt(eval_ad(expr["arg"], ad_env, defs_map, nvars, sqrt_bits, want_d2), sqrt_bits)
    if op == "exp":
        return ad_exp(eval_ad(expr["arg"], ad_env, defs_map, nvars, sqrt_bits, want_d2))
    if op == "ln":
        return ad_ln(eval_ad(expr["arg"], ad_env, defs_map, nvars, sqrt_bits, want_d2))
    if op == "sin":
        return ad_sin(eval_ad(expr["arg"], ad_env, defs_map, nvars, sqrt_bits, want_d2))
    if op == "cos":
        return ad_cos(eval_ad(expr["arg"], ad_env, defs_map, nvars, sqrt_bits, want_d2))
    if op == "atan":
        return ad_atan(eval_ad(expr["arg"], ad_env, defs_map, nvars, sqrt_bits, want_d2))
    if op == "round_f32":
        return ad_round_ieee(eval_ad(expr["arg"], ad_env, defs_map, nvars, sqrt_bits, want_d2), OVF_F32, MAX_F32, EPS_F32, DELTA_F32)
    if op == "round_f64":
        return ad_round_ieee(eval_ad(expr["arg"], ad_env, defs_map, nvars, sqrt_bits, want_d2), OVF_F64, MAX_F64, EPS_F64, DELTA_F64)
    if op == "f32_add":
        return ad_round_ieee(
            ad_add(
                eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
                eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
            ),
            OVF_F32,
            MAX_F32,
            EPS_F32,
            DELTA_F32,
        )
    if op == "f32_sub":
        return ad_round_ieee(
            ad_sub(
                eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
                eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
            ),
            OVF_F32,
            MAX_F32,
            EPS_F32,
            DELTA_F32,
        )
    if op == "f32_mul":
        return ad_round_ieee(
            ad_mul(
                eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
                eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
            ),
            OVF_F32,
            MAX_F32,
            EPS_F32,
            DELTA_F32,
        )
    if op == "f32_div":
        return ad_round_ieee(
            ad_div(
                eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
                eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
            ),
            OVF_F32,
            MAX_F32,
            EPS_F32,
            DELTA_F32,
        )
    if op == "f32_sqrt":
        return ad_round_ieee(
            ad_sqrt(eval_ad(expr["arg"], ad_env, defs_map, nvars, sqrt_bits, want_d2), sqrt_bits),
            OVF_F32,
            MAX_F32,
            EPS_F32,
            DELTA_F32,
        )
    if op == "f64_add":
        return ad_round_ieee(
            ad_add(
                eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
                eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
            ),
            OVF_F64,
            MAX_F64,
            EPS_F64,
            DELTA_F64,
        )
    if op == "f64_sub":
        return ad_round_ieee(
            ad_sub(
                eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
                eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
            ),
            OVF_F64,
            MAX_F64,
            EPS_F64,
            DELTA_F64,
        )
    if op == "f64_mul":
        return ad_round_ieee(
            ad_mul(
                eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
                eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
            ),
            OVF_F64,
            MAX_F64,
            EPS_F64,
            DELTA_F64,
        )
    if op == "f64_div":
        return ad_round_ieee(
            ad_div(
                eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
                eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2),
            ),
            OVF_F64,
            MAX_F64,
            EPS_F64,
            DELTA_F64,
        )
    if op == "f64_sqrt":
        return ad_round_ieee(
            ad_sqrt(eval_ad(expr["arg"], ad_env, defs_map, nvars, sqrt_bits, want_d2), sqrt_bits),
            OVF_F64,
            MAX_F64,
            EPS_F64,
            DELTA_F64,
        )
    if op == "abs":
        ua = eval_ad(expr["arg"], ad_env, defs_map, nvars, sqrt_bits, want_d2)
        if not ua[0]:
            return NON_SMOOTH_AD
        if ua[1][0] > 0 and ua[2][0] > 0:
            return ua
        if ua[1][1] < 0 and ua[2][1] < 0:
            nd2 = None if ua[5] is None else iv_neg(ua[5])
            return (True, iv_neg(ua[1]), iv_neg(ua[2]), [iv_neg(g) for g in ua[3]], ua[4], nd2)
        return NON_SMOOTH_AD
    if op == "min":
        ua = eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2)
        ub = eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2)
        if not ua[0] or not ub[0]:
            return NON_SMOOTH_AD
        if ua[1][1] < ub[1][0] and ua[2][1] < ub[2][0]:
            return ua
        if ub[1][1] < ua[1][0] and ub[2][1] < ua[2][0]:
            return ub
        return NON_SMOOTH_AD
    if op == "max":
        ua = eval_ad(expr["lhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2)
        ub = eval_ad(expr["rhs"], ad_env, defs_map, nvars, sqrt_bits, want_d2)
        if not ua[0] or not ub[0]:
            return NON_SMOOTH_AD
        if ua[1][0] > ub[1][1] and ua[2][0] > ub[2][1]:
            return ua
        if ub[1][0] > ua[1][1] and ub[2][0] > ua[2][1]:
            return ub
        return NON_SMOOTH_AD
    return NON_SMOOTH_AD


def eval_ideal(expr, ideal_env, defs_map, sqrt_bits):
    if expr is None:
        zero = Fraction(0, 1)
        return (zero, zero)
    op = expr["op"]
    one = Fraction(1, 1)
    if op == "rat":
        q = parse_exact_rat(expr["val"])
        return (q, q)
    if op == "pi":
        return PI_IV
    if op == "e":
        return E_IV
    if op == "var":
        return ideal_env.get(expr["name"])
    if op == "let":
        va = eval_ideal(expr["val"], ideal_env, defs_map, sqrt_bits)
        if va is None:
            return None
        ext = dict(ideal_env)
        ext[expr["name"]] = va
        return eval_ideal(expr["body"], ext, defs_map, sqrt_bits)
    if op == "call":
        d = defs_map[expr["name"]]
        if d["ret_type"] != "Real":
            return None
        cenv = {}
        for arg_e, pm in zip(expr["args"], d["params"]):
            if pm["type"] != "Real":
                return None
            aiv = eval_ideal(arg_e, ideal_env, defs_map, sqrt_bits)
            if aiv is None:
                return None
            cenv[pm["name"]] = aiv
        return eval_ideal(d["body"], cenv, defs_map, sqrt_bits)
    if op == "neg":
        ua = eval_ideal(expr["arg"], ideal_env, defs_map, sqrt_bits)
        return None if ua is None else iv_neg(ua)
    if op in ("round_f32", "round_f64"):
        return eval_ideal(expr["arg"], ideal_env, defs_map, sqrt_bits)
    if op in ("add", "f32_add", "f64_add"):
        ua = eval_ideal(expr["lhs"], ideal_env, defs_map, sqrt_bits)
        if ua is None:
            return None
        ub = eval_ideal(expr["rhs"], ideal_env, defs_map, sqrt_bits)
        return None if ub is None else iv_add(ua, ub)
    if op in ("sub", "f32_sub", "f64_sub"):
        ua = eval_ideal(expr["lhs"], ideal_env, defs_map, sqrt_bits)
        if ua is None:
            return None
        ub = eval_ideal(expr["rhs"], ideal_env, defs_map, sqrt_bits)
        return None if ub is None else iv_sub(ua, ub)
    if op in ("mul", "f32_mul", "f64_mul"):
        ua = eval_ideal(expr["lhs"], ideal_env, defs_map, sqrt_bits)
        if ua is None:
            return None
        ub = eval_ideal(expr["rhs"], ideal_env, defs_map, sqrt_bits)
        return None if ub is None else iv_mul(ua, ub)
    if op in ("div", "f32_div", "f64_div"):
        ua = eval_ideal(expr["lhs"], ideal_env, defs_map, sqrt_bits)
        if ua is None:
            return None
        ub = eval_ideal(expr["rhs"], ideal_env, defs_map, sqrt_bits)
        return None if ub is None else iv_div(ua, ub)
    if op == "pow":
        k = expr["exp"]
        if k == 0:
            return (one, one)
        ua = eval_ideal(expr["base"], ideal_env, defs_map, sqrt_bits)
        if ua is None:
            return None
        if k == 1:
            return ua
        return iv_pow(ua, k)
    if op in ("sqrt", "f32_sqrt", "f64_sqrt"):
        ua = eval_ideal(expr["arg"], ideal_env, defs_map, sqrt_bits)
        if ua is None or ua[0] <= 0:
            return None
        si = iv_sqrt(ua, sqrt_bits)
        if si is None or si[0] <= 0:
            return None
        return si
    if op == "exp":
        ua = eval_ideal(expr["arg"], ideal_env, defs_map, sqrt_bits)
        return None if ua is None else iv_exp(ua)
    if op == "ln":
        ua = eval_ideal(expr["arg"], ideal_env, defs_map, sqrt_bits)
        return None if (ua is None or ua[0] <= 0) else iv_ln(ua)
    if op == "sin":
        ua = eval_ideal(expr["arg"], ideal_env, defs_map, sqrt_bits)
        return None if ua is None else iv_sin(ua)
    if op == "cos":
        ua = eval_ideal(expr["arg"], ideal_env, defs_map, sqrt_bits)
        return None if ua is None else iv_cos(ua)
    if op == "atan":
        ua = eval_ideal(expr["arg"], ideal_env, defs_map, sqrt_bits)
        return None if ua is None else iv_atan(ua)
    if op == "abs":
        ua = eval_ideal(expr["arg"], ideal_env, defs_map, sqrt_bits)
        if ua is None:
            return None
        if ua[0] > 0:
            return ua
        if ua[1] < 0:
            return iv_neg(ua)
        return None
    if op == "min":
        ua = eval_ideal(expr["lhs"], ideal_env, defs_map, sqrt_bits)
        ub = eval_ideal(expr["rhs"], ideal_env, defs_map, sqrt_bits)
        if ua is None or ub is None:
            return None
        if ua[1] < ub[0]:
            return ua
        if ub[1] < ua[0]:
            return ub
        return None
    if op == "max":
        ua = eval_ideal(expr["lhs"], ideal_env, defs_map, sqrt_bits)
        ub = eval_ideal(expr["rhs"], ideal_env, defs_map, sqrt_bits)
        if ua is None or ub is None:
            return None
        if ua[0] > ub[1]:
            return ua
        if ub[0] > ua[1]:
            return ub
        return None
    return None


def expr_is_bool(expr, val_env, defs_map):
    op = expr["op"]
    if op in ("bool", "not") or op in CMP_OPS or op in BINARY_BOOL_OPS:
        return True
    if op == "var":
        entry = val_env.get(expr["name"])
        return entry is not None and entry[0] == "Bool"
    if op == "let":
        v_is_b = expr_is_bool(expr["val"], val_env, defs_map)
        ext = dict(val_env)
        ext[expr["name"]] = ("Bool" if v_is_b else "Real", None)
        return expr_is_bool(expr["body"], ext, defs_map)
    if op == "ite":
        return expr_is_bool(expr["then"], val_env, defs_map)
    if op == "call":
        return defs_map[expr["name"]]["ret_type"] == "Bool"
    return False


def eval_real(expr, val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits):
    op = expr["op"]
    if op == "rat":
        q = parse_exact_rat(expr["val"])
        return (q, q)
    if op == "pi":
        return PI_IV
    if op == "e":
        return E_IV
    if op == "var":
        entry = val_env.get(expr["name"])
        if entry is None or entry[0] != "Real":
            return None
        return entry[1]
    if op == "let":
        ext = dict(val_env)
        if expr_is_bool(expr["val"], val_env, defs_map):
            bv = eval_bool(expr["val"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
            if bv == "DomainError":
                return None
            ext[expr["name"]] = ("Bool", bv)
        else:
            rv = eval_real(expr["val"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
            if rv is None:
                return None
            ext[expr["name"]] = ("Real", rv)
        return eval_real(expr["body"], ext, defs_map, var_names, top_box, False, sqrt_bits)
    if op == "call":
        d = defs_map[expr["name"]]
        cenv = {}
        for arg_e, pm in zip(expr["args"], d["params"]):
            if pm["type"] == "Bool":
                bv = eval_bool(arg_e, val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
                if bv == "DomainError":
                    return None
                cenv[pm["name"]] = ("Bool", bv)
            else:
                rv = eval_real(arg_e, val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
                if rv is None:
                    return None
                cenv[pm["name"]] = ("Real", rv)
        return eval_real(d["body"], cenv, defs_map, var_names, top_box, False, sqrt_bits)
    if op == "neg":
        a = eval_real(expr["arg"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        return None if a is None else iv_neg(a)
    if op == "abs":
        a = eval_real(expr["arg"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if a is None:
            return None
        if use_top_ad and a[0] <= 0 <= a[1] and a[0] < a[1]:
            a = tighten_smooth_diff(expr["arg"], None, defs_map, var_names, top_box, a, sqrt_bits)
        return iv_abs(a)
    if op == "sqrt":
        a = eval_real(expr["arg"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        return None if a is None else iv_sqrt(a, sqrt_bits)
    if op == "exp":
        a = eval_real(expr["arg"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        return None if a is None else iv_exp(a)
    if op == "ln":
        a = eval_real(expr["arg"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        return None if a is None else iv_ln(a)
    if op == "sin":
        a = eval_real(expr["arg"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        return None if a is None else iv_sin(a)
    if op == "cos":
        a = eval_real(expr["arg"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        return None if a is None else iv_cos(a)
    if op == "atan":
        a = eval_real(expr["arg"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        return None if a is None else iv_atan(a)
    if op == "round_f32":
        a = eval_real(expr["arg"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        return None if a is None else round_f32(a)
    if op == "round_f64":
        a = eval_real(expr["arg"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        return None if a is None else round_f64(a)
    if op == "f32_sqrt":
        a = eval_real(expr["arg"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if a is None:
            return None
        s = iv_sqrt(a, sqrt_bits)
        return None if s is None else round_f32(s)
    if op == "f64_sqrt":
        a = eval_real(expr["arg"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if a is None:
            return None
        s = iv_sqrt(a, sqrt_bits)
        return None if s is None else round_f64(s)
    if op == "pow":
        a = eval_real(expr["base"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        return None if a is None else iv_pow(a, expr["exp"])
    if op in BINARY_REAL_OPS:
        a = eval_real(expr["lhs"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if a is None:
            return None
        b = eval_real(expr["rhs"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if b is None:
            return None
        if op == "add":
            return iv_add(a, b)
        if op == "sub":
            return iv_sub(a, b)
        if op == "mul":
            return iv_mul(a, b)
        if op == "div":
            return iv_div(a, b)
        if op == "min":
            return iv_min(a, b)
        if op == "max":
            return iv_max(a, b)
        if op == "f32_add":
            return round_f32(iv_add(a, b))
        if op == "f32_sub":
            return round_f32(iv_sub(a, b))
        if op == "f32_mul":
            return round_f32(iv_mul(a, b))
        if op == "f32_div":
            q = iv_div(a, b)
            return None if q is None else round_f32(q)
        if op == "f64_add":
            return round_f64(iv_add(a, b))
        if op == "f64_sub":
            return round_f64(iv_sub(a, b))
        if op == "f64_mul":
            return round_f64(iv_mul(a, b))
        if op == "f64_div":
            q = iv_div(a, b)
            return None if q is None else round_f64(q)
    if op == "ite":
        cv = eval_bool(expr["cond"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if cv == "DomainError":
            return None
        if cv == "True":
            return eval_real(expr["then"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if cv == "False":
            return eval_real(expr["else"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        tv = eval_real(expr["then"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if tv is None:
            return None
        ev = eval_real(expr["else"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if ev is None:
            return None
        return (min(tv[0], ev[0]), max(tv[1], ev[1]))
    return None


def make_box_val_env(var_names, box):
    return {nm: ("Real", iv) for nm, iv in zip(var_names, box)}


def make_box_ad_env(var_names, box, want_d2=True):
    n = len(var_names)
    zero = ZERO_RAT
    one = ONE_RAT
    zd2 = (zero, zero) if (want_d2 and n == 1) else None
    out = {}
    for idx, (nm, iv) in enumerate(zip(var_names, box)):
        grad = [(one, one) if j == idx else (zero, zero) for j in range(n)]
        out[nm] = (True, iv, iv, grad, zero, zd2)
    return out


def _cmp_decided(op, lo, hi):
    if op is None:
        return False
    if op == "le":
        return hi <= 0 or lo > 0
    if op == "lt":
        return hi < 0 or lo >= 0
    if op == "ge":
        return lo >= 0 or hi < 0
    if op == "gt":
        return lo > 0 or hi <= 0
    if op == "eq":
        return (lo == 0 and hi == 0) or hi < 0 or lo > 0
    return hi < 0 or lo > 0 or (lo == 0 and hi == 0)


def _finalize_bounds(raw_diff, ideal_lo, ideal_hi, tot_err):
    best_lo = max(raw_diff[0], ideal_lo - tot_err)
    best_hi = min(raw_diff[1], ideal_hi + tot_err)
    if best_lo <= best_hi:
        return (best_lo, best_hi)
    return raw_diff


def _expr_can_be_smooth(expr, defs_map):
    if expr is None:
        return True
    op = expr["op"]
    if op in ("rat", "var") or op in CONST_REAL_OPS:
        return True
    if op in ("ite", "bool", "not") or op in CMP_OPS or op in BINARY_BOOL_OPS:
        return False
    if op == "pow":
        return _expr_can_be_smooth(expr["base"], defs_map)
    if op in UNARY_REAL_OPS:
        return _expr_can_be_smooth(expr["arg"], defs_map)
    if op == "let":
        return _expr_can_be_smooth(expr["val"], defs_map) and _expr_can_be_smooth(expr["body"], defs_map)
    if op in BINARY_REAL_OPS:
        return _expr_can_be_smooth(expr["lhs"], defs_map) and _expr_can_be_smooth(expr["rhs"], defs_map)
    if op == "call":
        d = defs_map[expr["name"]]
        if d["ret_type"] != "Real" or not _expr_can_be_smooth(d["body"], defs_map):
            return False
        return all(_expr_can_be_smooth(a, defs_map) for a in expr["args"])
    return False


JET_WIDEN_BITS = 256
ZERO_IV = (ZERO_RAT, ZERO_RAT)


def _jet_w(iv):
    return widen_iv_bits(iv, JET_WIDEN_BITS)


def _jet_const(iv, deg):
    return [iv] + [ZERO_IV] * deg


def _jet_add(a, b, deg):
    if a is None or b is None:
        return None
    return [_jet_w(iv_add(a[k], b[k])) for k in range(deg + 1)]


def _jet_sub(a, b, deg):
    if a is None or b is None:
        return None
    return [_jet_w(iv_sub(a[k], b[k])) for k in range(deg + 1)]


def _jet_neg(a, deg):
    if a is None:
        return None
    return [iv_neg(a[k]) for k in range(deg + 1)]


def _jet_mul(a, b, deg):
    if a is None or b is None:
        return None
    out = []
    for k in range(deg + 1):
        acc = iv_mul(a[0], b[k])
        for j in range(1, k + 1):
            acc = iv_add(acc, iv_mul(a[j], b[k - j]))
        out.append(_jet_w(acc))
    return out


def _jet_sqr(a, deg):
    if a is None:
        return None
    out = []
    for k in range(deg + 1):
        acc = ZERO_IV
        j = 0
        while 2 * j < k:
            term = iv_mul(TWO_IV, iv_mul(a[j], a[k - j]))
            acc = term if j == 0 else iv_add(acc, term)
            j += 1
        if (k & 1) == 0:
            sq = iv_pow(a[k >> 1], 2)
            if sq is None:
                return None
            acc = sq if k == 0 else iv_add(acc, sq)
        out.append(_jet_w(acc))
    return out


def _jet_div(a, b, deg):
    if a is None or b is None:
        return None
    w0 = iv_div(a[0], b[0])
    if w0 is None:
        return None
    out = [_jet_w(w0)]
    for k in range(1, deg + 1):
        num = a[k]
        for j in range(k):
            num = iv_sub(num, iv_mul(out[j], b[k - j]))
        wk = iv_div(num, b[0])
        if wk is None:
            return None
        out.append(_jet_w(wk))
    return out


def _jet_pow(a, exp, deg):
    if a is None:
        return None
    if exp == 0:
        return _jet_const(ONE_IV, deg)
    if exp == 1:
        return a
    if exp < 0:
        if a[0][0] <= 0 <= a[0][1]:
            return None
        pos = _jet_pow(a, -exp, deg)
        if pos is None:
            return None
        return _jet_div(_jet_const(ONE_IV, deg), pos, deg)
    if exp == 2:
        return _jet_sqr(a, deg)
    res = None
    base = a
    n = exp
    while n > 0:
        if (n & 1) == 1:
            res = base if res is None else _jet_mul(res, base, deg)
            if res is None:
                return None
        n >>= 1
        if n > 0:
            base = _jet_sqr(base, deg)
            if base is None:
                return None
    p0 = iv_pow(a[0], exp)
    if p0 is None or res is None:
        return None
    res = list(res)
    res[0] = _jet_w(p0)
    return res


def _jet_sqrt(a, sqrt_bits, deg):
    if a is None or a[0][0] <= 0:
        return None
    w0 = iv_sqrt(a[0], sqrt_bits)
    if w0 is None or w0[0] <= 0:
        return None
    denom = iv_mul(TWO_IV, w0)
    out = [_jet_w(w0)]
    for k in range(1, deg + 1):
        num = a[k]
        j = 1
        while 2 * j < k:
            num = iv_sub(num, iv_mul(TWO_IV, iv_mul(out[j], out[k - j])))
            j += 1
        if (k & 1) == 0:
            sq = iv_pow(out[k >> 1], 2)
            if sq is None:
                return None
            num = iv_sub(num, sq)
        wk = iv_div(num, denom)
        if wk is None:
            return None
        out.append(_jet_w(wk))
    return out


def _jet_exp(a, deg):
    if a is None:
        return None
    w0 = iv_exp(a[0])
    if w0 is None:
        return None
    out = [_jet_w(w0)]
    for k in range(1, deg + 1):
        acc = ZERO_IV
        for j in range(1, k + 1):
            jf = Fraction(j, 1)
            term = iv_mul((jf, jf), iv_mul(a[j], out[k - j]))
            acc = term if j == 1 else iv_add(acc, term)
        inv_k = Fraction(1, k)
        out.append(_jet_w(iv_mul((inv_k, inv_k), acc)))
    return out


def _jet_ln(a, deg):
    if a is None or a[0][0] <= 0:
        return None
    w0 = iv_ln(a[0])
    if w0 is None:
        return None
    out = [_jet_w(w0)]
    for k in range(1, deg + 1):
        kf = Fraction(k, 1)
        num = iv_mul((kf, kf), a[k])
        for j in range(1, k):
            jf = Fraction(j, 1)
            num = iv_sub(num, iv_mul((jf, jf), iv_mul(out[j], a[k - j])))
        denom = iv_mul((kf, kf), a[0])
        wk = iv_div(num, denom)
        if wk is None:
            return None
        out.append(_jet_w(wk))
    return out


def _jet_sincos(a, deg):
    if a is None:
        return None, None
    s0, c0 = _iv_sincos(a[0])
    if s0 is None or c0 is None:
        return None, None
    s_out = [_jet_w(s0)]
    c_out = [_jet_w(c0)]
    for k in range(1, deg + 1):
        acc_s = ZERO_IV
        acc_c = ZERO_IV
        for j in range(1, k + 1):
            jf = Fraction(j, 1)
            j_uj = iv_mul((jf, jf), a[j])
            ts = iv_mul(j_uj, c_out[k - j])
            tc = iv_mul(j_uj, s_out[k - j])
            acc_s = ts if j == 1 else iv_add(acc_s, ts)
            acc_c = tc if j == 1 else iv_add(acc_c, tc)
        inv_k = Fraction(1, k)
        neg_inv_k = Fraction(-1, k)
        s_out.append(_jet_w(iv_mul((inv_k, inv_k), acc_s)))
        c_out.append(_jet_w(iv_mul((neg_inv_k, neg_inv_k), acc_c)))
    return s_out, c_out


def _jet_atan(a, deg):
    if a is None:
        return None
    w0 = iv_atan(a[0])
    if w0 is None:
        return None
    sq = _jet_sqr(a, deg)
    if sq is None:
        return None
    q = _jet_add(_jet_const(ONE_IV, deg), sq, deg)
    if q is None:
        return None
    out = [_jet_w(w0)]
    for k in range(1, deg + 1):
        kf = Fraction(k, 1)
        num = iv_mul((kf, kf), a[k])
        for j in range(1, k):
            jf = Fraction(j, 1)
            num = iv_sub(num, iv_mul((jf, jf), iv_mul(out[j], q[k - j])))
        denom = iv_mul((kf, kf), q[0])
        wk = iv_div(num, denom)
        if wk is None:
            return None
        out.append(_jet_w(wk))
    return out


def eval_jet1d(expr, jet_env, defs_map, sqrt_bits, deg):
    if expr is None:
        return _jet_const(ZERO_IV, deg)
    op = expr["op"]
    if op == "rat":
        q = parse_exact_rat(expr["val"])
        return _jet_const((q, q), deg)
    if op == "pi":
        return _jet_const(PI_IV, deg)
    if op == "e":
        return _jet_const(E_IV, deg)
    if op == "var":
        return jet_env.get(expr["name"])
    if op == "let":
        vj = eval_jet1d(expr["val"], jet_env, defs_map, sqrt_bits, deg)
        if vj is None:
            return None
        nm = expr["name"]
        had_prev = nm in jet_env
        prev = jet_env.get(nm)
        jet_env[nm] = vj
        try:
            return eval_jet1d(expr["body"], jet_env, defs_map, sqrt_bits, deg)
        finally:
            if had_prev:
                jet_env[nm] = prev
            else:
                del jet_env[nm]
    if op == "call":
        d = defs_map[expr["name"]]
        if d["ret_type"] != "Real":
            return None
        cenv = {}
        for arg_e, pm in zip(expr["args"], d["params"]):
            if pm["type"] != "Real":
                return None
            aj = eval_jet1d(arg_e, jet_env, defs_map, sqrt_bits, deg)
            if aj is None:
                return None
            cenv[pm["name"]] = aj
        return eval_jet1d(d["body"], cenv, defs_map, sqrt_bits, deg)
    if op == "neg":
        return _jet_neg(eval_jet1d(expr["arg"], jet_env, defs_map, sqrt_bits, deg), deg)
    if op in ("round_f32", "round_f64"):
        return eval_jet1d(expr["arg"], jet_env, defs_map, sqrt_bits, deg)
    if op in ("add", "f32_add", "f64_add"):
        return _jet_add(
            eval_jet1d(expr["lhs"], jet_env, defs_map, sqrt_bits, deg),
            eval_jet1d(expr["rhs"], jet_env, defs_map, sqrt_bits, deg),
            deg,
        )
    if op in ("sub", "f32_sub", "f64_sub"):
        return _jet_sub(
            eval_jet1d(expr["lhs"], jet_env, defs_map, sqrt_bits, deg),
            eval_jet1d(expr["rhs"], jet_env, defs_map, sqrt_bits, deg),
            deg,
        )
    if op in ("mul", "f32_mul", "f64_mul"):
        return _jet_mul(
            eval_jet1d(expr["lhs"], jet_env, defs_map, sqrt_bits, deg),
            eval_jet1d(expr["rhs"], jet_env, defs_map, sqrt_bits, deg),
            deg,
        )
    if op in ("div", "f32_div", "f64_div"):
        return _jet_div(
            eval_jet1d(expr["lhs"], jet_env, defs_map, sqrt_bits, deg),
            eval_jet1d(expr["rhs"], jet_env, defs_map, sqrt_bits, deg),
            deg,
        )
    if op == "pow":
        return _jet_pow(eval_jet1d(expr["base"], jet_env, defs_map, sqrt_bits, deg), expr["exp"], deg)
    if op in ("sqrt", "f32_sqrt", "f64_sqrt"):
        return _jet_sqrt(eval_jet1d(expr["arg"], jet_env, defs_map, sqrt_bits, deg), sqrt_bits, deg)
    if op == "exp":
        return _jet_exp(eval_jet1d(expr["arg"], jet_env, defs_map, sqrt_bits, deg), deg)
    if op == "ln":
        return _jet_ln(eval_jet1d(expr["arg"], jet_env, defs_map, sqrt_bits, deg), deg)
    if op == "sin":
        return _jet_sincos(eval_jet1d(expr["arg"], jet_env, defs_map, sqrt_bits, deg), deg)[0]
    if op == "cos":
        return _jet_sincos(eval_jet1d(expr["arg"], jet_env, defs_map, sqrt_bits, deg), deg)[1]
    if op == "atan":
        return _jet_atan(eval_jet1d(expr["arg"], jet_env, defs_map, sqrt_bits, deg), deg)
    if op == "abs":
        ua = eval_jet1d(expr["arg"], jet_env, defs_map, sqrt_bits, deg)
        if ua is None:
            return None
        if ua[0][0] > 0:
            return ua
        if ua[0][1] < 0:
            return _jet_neg(ua, deg)
        return None
    if op == "min":
        ua = eval_jet1d(expr["lhs"], jet_env, defs_map, sqrt_bits, deg)
        ub = eval_jet1d(expr["rhs"], jet_env, defs_map, sqrt_bits, deg)
        if ua is None or ub is None:
            return None
        if ua[0][1] < ub[0][0]:
            return ua
        if ub[0][1] < ua[0][0]:
            return ub
        return None
    if op == "max":
        ua = eval_jet1d(expr["lhs"], jet_env, defs_map, sqrt_bits, deg)
        ub = eval_jet1d(expr["rhs"], jet_env, defs_map, sqrt_bits, deg)
        if ua is None or ub is None:
            return None
        if ua[0][0] > ub[0][1]:
            return ua
        if ub[0][0] > ua[0][1]:
            return ub
        return None
    return None


def make_1d_jet_env(var_name, iv, deg):
    out = [iv]
    if deg >= 1:
        out.append(ONE_IV)
    for _ in range(2, deg + 1):
        out.append(ZERO_IV)
    return {var_name: out}


def _quad_poly_bounds(c1, c2, dlo, dhi, rad_sq):
    a0 = (c2[0] + c2[1]) * HALF_RAT
    b0 = (c1[0] + c1[1]) * HALF_RAT
    v_lo = (a0 * dlo + b0) * dlo
    v_hi = (a0 * dhi + b0) * dhi
    q_min = min(v_lo, v_hi)
    q_max = max(v_lo, v_hi)
    if a0 != 0:
        d_star = -b0 / (TWO_RAT * a0)
        if dlo <= d_star <= dhi:
            v_star = -(b0 * b0) / (Fraction(4, 1) * a0)
            if a0 > 0:
                q_min = min(q_min, v_star)
            else:
                q_max = max(q_max, v_star)
    base = (q_min, q_max)
    rem_c1 = (c1[0] - b0, c1[1] - b0)
    rem_c2 = (c2[0] - a0, c2[1] - a0)
    if rem_c1[0] == 0 and rem_c1[1] == 0 and rem_c2[0] == 0 and rem_c2[1] == 0:
        return base
    rem = iv_add(iv_mul(rem_c1, (dlo, dhi)), iv_mul(rem_c2, (ZERO_RAT, rad_sq)))
    return iv_add(base, rem)


def tighten_smooth_linear(lhs_e, rhs_e, add_rhs, defs_map, var_names, box, raw_comb, sqrt_bits, cmp_op=None):
    comb_iv = iv_add if add_rhs else iv_sub
    nvars = len(var_names)
    if nvars == 0 or len(box) != nvars:
        return raw_comb
    if not _expr_can_be_smooth(lhs_e, defs_map) or not _expr_can_be_smooth(rhs_e, defs_map):
        return raw_comb
    ad_env = make_box_ad_env(var_names, box, True)
    ad_l = eval_ad(lhs_e, ad_env, defs_map, nvars, sqrt_bits, True)
    if not ad_l[0]:
        return raw_comb
    ad_r = eval_ad(rhs_e, ad_env, defs_map, nvars, sqrt_bits, True)
    if not ad_r[0]:
        return raw_comb
    tot_err = ad_l[4] + ad_r[4]
    ideal_comb = comb_iv(ad_l[2], ad_r[2])
    ideal_lo, ideal_hi = ideal_comb
    cur_best = _finalize_bounds(raw_comb, ideal_lo, ideal_hi, tot_err)
    if _cmp_decided(cmp_op, cur_best[0], cur_best[1]):
        return cur_best

    if not any(iv[0] < iv[1] for iv in box):
        return cur_best

    grad = [comb_iv(gl, gr) for gl, gr in zip(ad_l[3], ad_r[3])]
    has_mono = False
    b_min = []
    b_max = []
    for biv, gj in zip(box, grad):
        non_pt = biv[0] < biv[1]
        if non_pt and gj[0] >= 0:
            has_mono = True
            b_min.append((biv[0], biv[0]))
            b_max.append((biv[1], biv[1]))
        elif non_pt and gj[1] <= 0:
            has_mono = True
            b_min.append((biv[1], biv[1]))
            b_max.append((biv[0], biv[0]))
        else:
            b_min.append(biv)
            b_max.append(biv)
    if has_mono:
        if cmp_op in ("le", "lt"):
            env_max = dict(zip(var_names, b_max))
            max_l = eval_ideal(lhs_e, env_max, defs_map, sqrt_bits)
            max_r = eval_ideal(rhs_e, env_max, defs_map, sqrt_bits)
            if max_l is not None and max_r is not None:
                ideal_hi = min(ideal_hi, comb_iv(max_l, max_r)[1])
                cur_best = _finalize_bounds(raw_comb, ideal_lo, ideal_hi, tot_err)
                if _cmp_decided(cmp_op, cur_best[0], cur_best[1]):
                    return cur_best
            env_min = dict(zip(var_names, b_min))
            min_l = eval_ideal(lhs_e, env_min, defs_map, sqrt_bits)
            min_r = eval_ideal(rhs_e, env_min, defs_map, sqrt_bits)
            if min_l is not None and min_r is not None:
                ideal_lo = max(ideal_lo, comb_iv(min_l, min_r)[0])
                cur_best = _finalize_bounds(raw_comb, ideal_lo, ideal_hi, tot_err)
                if _cmp_decided(cmp_op, cur_best[0], cur_best[1]):
                    return cur_best
        else:
            env_min = dict(zip(var_names, b_min))
            min_l = eval_ideal(lhs_e, env_min, defs_map, sqrt_bits)
            min_r = eval_ideal(rhs_e, env_min, defs_map, sqrt_bits)
            if min_l is not None and min_r is not None:
                ideal_lo = max(ideal_lo, comb_iv(min_l, min_r)[0])
                cur_best = _finalize_bounds(raw_comb, ideal_lo, ideal_hi, tot_err)
                if _cmp_decided(cmp_op, cur_best[0], cur_best[1]):
                    return cur_best
            env_max = dict(zip(var_names, b_max))
            max_l = eval_ideal(lhs_e, env_max, defs_map, sqrt_bits)
            max_r = eval_ideal(rhs_e, env_max, defs_map, sqrt_bits)
            if max_l is not None and max_r is not None:
                ideal_hi = min(ideal_hi, comb_iv(max_l, max_r)[1])
                cur_best = _finalize_bounds(raw_comb, ideal_lo, ideal_hi, tot_err)
                if _cmp_decided(cmp_op, cur_best[0], cur_best[1]):
                    return cur_best

    mids = [(iv[0] + iv[1]) * HALF_RAT for iv in box]
    b_mid = [(m, m) for m in mids]

    if nvars == 1 and ad_l[5] is not None and ad_r[5] is not None:
        biv0 = box[0]
        m0 = mids[0]
        dlo = biv0[0] - m0
        dhi = biv0[1] - m0
        delta = (dlo, dhi)
        rad = max(abs(dlo), abs(dhi))
        rad_sq = rad * rad
        g2_box = comb_iv(ad_l[5], ad_r[5])

        mid_ad_env = make_box_ad_env(var_names, b_mid, False)
        ad_ml = eval_ad(lhs_e, mid_ad_env, defs_map, nvars, sqrt_bits, False)
        ad_mr = eval_ad(rhs_e, mid_ad_env, defs_map, nvars, sqrt_bits, False)
        if ad_ml[0] and ad_mr[0]:
            g0_mid = comb_iv(ad_ml[2], ad_mr[2])
            mvt = iv_add(g0_mid, iv_mul(grad[0], delta))
            ideal_lo = max(ideal_lo, mvt[0])
            ideal_hi = min(ideal_hi, mvt[1])
            cur_best = _finalize_bounds(raw_comb, ideal_lo, ideal_hi, tot_err)
            if _cmp_decided(cmp_op, cur_best[0], cur_best[1]):
                return cur_best
            g1_mid = comb_iv(ad_ml[3][0], ad_mr[3][0])
            delta_sq_half = (ZERO_RAT, rad_sq * HALF_RAT)
            t2 = iv_add(iv_add(g0_mid, iv_mul(g1_mid, delta)), iv_mul(g2_box, delta_sq_half))
            ideal_lo = max(ideal_lo, t2[0])
            ideal_hi = min(ideal_hi, t2[1])
            cur_best = _finalize_bounds(raw_comb, ideal_lo, ideal_hi, tot_err)
            if _cmp_decided(cmp_op, cur_best[0], cur_best[1]):
                return cur_best

        vnm = var_names[0]
        jl_box = eval_jet1d(lhs_e, make_1d_jet_env(vnm, biv0, 4), defs_map, sqrt_bits, 4)
        jr_box = eval_jet1d(rhs_e, make_1d_jet_env(vnm, biv0, 4), defs_map, sqrt_bits, 4) if jl_box is not None else None
        if jl_box is not None and jr_box is not None:
            jl_mid = eval_jet1d(lhs_e, make_1d_jet_env(vnm, (m0, m0), 3), defs_map, sqrt_bits, 3)
            jr_mid = eval_jet1d(rhs_e, make_1d_jet_env(vnm, (m0, m0), 3), defs_map, sqrt_bits, 3) if jl_mid is not None else None
            if jl_mid is not None and jr_mid is not None:
                c0 = comb_iv(jl_mid[0], jr_mid[0])
                c1 = comb_iv(jl_mid[1], jr_mid[1])
                c2 = comb_iv(jl_mid[2], jr_mid[2])
                c3 = comb_iv(jl_mid[3], jr_mid[3])
                c4_box = comb_iv(jl_box[4], jr_box[4])
                d2_iv = (ZERO_RAT, rad_sq)
                d3_iv = (dlo * dlo * dlo, dhi * dhi * dhi)
                d4_iv = (ZERO_RAT, rad_sq * rad_sq)
                lin_tangent = iv_add(c0, iv_mul(c1, delta))
                q12 = _quad_poly_bounds(c1, c2, dlo, dhi, rad_sq)
                t4 = iv_add(iv_add(iv_add(c0, q12), iv_mul(c3, d3_iv)), iv_mul(c4_box, d4_iv))
                ideal_lo = max(ideal_lo, t4[0])
                ideal_hi = min(ideal_hi, t4[1])
                cur_best = _finalize_bounds(raw_comb, ideal_lo, ideal_hi, tot_err)
                if _cmp_decided(cmp_op, cur_best[0], cur_best[1]):
                    return cur_best

                three_iv = (Fraction(3, 1), Fraction(3, 1))
                four_iv = (Fraction(4, 1), Fraction(4, 1))
                six_iv = (Fraction(6, 1), Fraction(6, 1))
                twelve_iv = (Fraction(12, 1), Fraction(12, 1))
                g1_t3 = iv_add(
                    iv_add(iv_add(c1, iv_mul(iv_mul(TWO_IV, c2), delta)), iv_mul(iv_mul(three_iv, c3), d2_iv)),
                    iv_mul(iv_mul(four_iv, c4_box), d3_iv),
                )
                g2_t2 = iv_add(
                    iv_add(iv_mul(TWO_IV, c2), iv_mul(iv_mul(six_iv, c3), delta)),
                    iv_mul(iv_mul(twelve_iv, c4_box), d2_iv),
                )
                g2_lo = max(g2_box[0], g2_t2[0])
                g2_hi = min(g2_box[1], g2_t2[1])
                if g2_lo >= 0:
                    ideal_lo = max(ideal_lo, lin_tangent[0])
                if g2_hi <= 0:
                    ideal_hi = min(ideal_hi, lin_tangent[1])
                if g2_lo >= 0 or g2_hi <= 0:
                    cur_best = _finalize_bounds(raw_comb, ideal_lo, ideal_hi, tot_err)
                    if _cmp_decided(cmp_op, cur_best[0], cur_best[1]):
                        return cur_best
                if g1_t3[0] >= 0 or g1_t3[1] <= 0 or g2_lo >= 0 or g2_hi <= 0:
                    env_a = {vnm: (biv0[0], biv0[0])}
                    env_b = {vnm: (biv0[1], biv0[1])}
                    la = eval_ideal(lhs_e, env_a, defs_map, sqrt_bits)
                    ra = eval_ideal(rhs_e, env_a, defs_map, sqrt_bits)
                    lb = eval_ideal(lhs_e, env_b, defs_map, sqrt_bits)
                    rb = eval_ideal(rhs_e, env_b, defs_map, sqrt_bits)
                    if la is not None and ra is not None and lb is not None and rb is not None:
                        ga = comb_iv(la, ra)
                        gb = comb_iv(lb, rb)
                        if g1_t3[0] >= 0:
                            ideal_lo = max(ideal_lo, ga[0])
                            ideal_hi = min(ideal_hi, gb[1])
                        elif g1_t3[1] <= 0:
                            ideal_lo = max(ideal_lo, gb[0])
                            ideal_hi = min(ideal_hi, ga[1])
                        else:
                            if g2_lo >= 0:
                                ideal_hi = min(ideal_hi, max(ga[1], gb[1]))
                            if g2_hi <= 0:
                                ideal_lo = max(ideal_lo, min(ga[0], gb[0]))
                        cur_best = _finalize_bounds(raw_comb, ideal_lo, ideal_hi, tot_err)
        return cur_best

    env_mid = dict(zip(var_names, b_mid))
    mid_l = eval_ideal(lhs_e, env_mid, defs_map, sqrt_bits)
    mid_r = eval_ideal(rhs_e, env_mid, defs_map, sqrt_bits)
    if mid_l is not None and mid_r is not None:
        mvt = comb_iv(mid_l, mid_r)
        for biv, mj, gj in zip(box, mids, grad):
            delta = (biv[0] - mj, biv[1] - mj)
            mvt = iv_add(mvt, iv_mul(gj, delta))
        ideal_lo = max(ideal_lo, mvt[0])
        ideal_hi = min(ideal_hi, mvt[1])
        cur_best = _finalize_bounds(raw_comb, ideal_lo, ideal_hi, tot_err)
    return cur_best


def tighten_smooth_diff(lhs_e, rhs_e, defs_map, var_names, box, raw_diff, sqrt_bits, cmp_op=None):
    return tighten_smooth_linear(lhs_e, rhs_e, False, defs_map, var_names, box, raw_diff, sqrt_bits, cmp_op)


def _cmp_iv_kleene(op, lv, rv):
    if op == "le":
        return "True" if lv[1] <= rv[0] else ("False" if lv[0] > rv[1] else "Unknown")
    if op == "lt":
        return "True" if lv[1] < rv[0] else ("False" if lv[0] >= rv[1] else "Unknown")
    if op == "ge":
        return "True" if lv[0] >= rv[1] else ("False" if lv[1] < rv[0] else "Unknown")
    if op == "gt":
        return "True" if lv[0] > rv[1] else ("False" if lv[1] <= rv[0] else "Unknown")
    if op == "eq":
        if lv[0] == lv[1] and rv[0] == rv[1] and lv[0] == rv[0]:
            return "True"
        if lv[1] < rv[0] or lv[0] > rv[1]:
            return "False"
        return "Unknown"
    if lv[1] < rv[0] or lv[0] > rv[1]:
        return "True"
    if lv[0] == lv[1] and rv[0] == rv[1] and lv[0] == rv[0]:
        return "False"
    return "Unknown"


def _expr_is_pure_const(expr):
    op = expr["op"]
    if op == "rat" or op in CONST_REAL_OPS:
        return True
    if op in ("neg", "abs"):
        return _expr_is_pure_const(expr["arg"])
    if op == "pow":
        return _expr_is_pure_const(expr["base"])
    if op in ("add", "sub", "mul", "div", "min", "max"):
        return _expr_is_pure_const(expr["lhs"]) and _expr_is_pure_const(expr["rhs"])
    return False


def _try_eval_shared_lhs_and(e1, e2, val_env, defs_map, var_names, top_box, sqrt_bits):
    op1 = e1["op"]
    op2 = e2["op"]
    if op1 not in ("le", "lt", "ge", "gt") or op2 not in ("le", "lt", "ge", "gt"):
        return None
    r1 = e1["rhs"]
    r2 = e2["rhs"]
    if not _expr_is_pure_const(r1) or not _expr_is_pure_const(r2):
        return None
    l1 = e1["lhs"]
    if l1 != e2["lhs"]:
        return None
    lv = eval_real(l1, val_env, defs_map, var_names, top_box, True, sqrt_bits)
    if lv is None:
        return "DomainError"
    rv1 = eval_real(r1, val_env, defs_map, var_names, top_box, False, sqrt_bits)
    if rv1 is None:
        return "DomainError"
    k1_raw = _cmp_iv_kleene(op1, lv, rv1)
    if k1_raw == "False":
        return "False"
    rv2 = eval_real(r2, val_env, defs_map, var_names, top_box, False, sqrt_bits)
    if rv2 is None:
        return "DomainError"
    k2_raw = _cmp_iv_kleene(op2, lv, rv2)
    if k1_raw == "True" and k2_raw == "True":
        return "True"
    if k2_raw == "False":
        return "False"
    tight_l = tighten_smooth_diff(l1, None, defs_map, var_names, top_box, lv, sqrt_bits, None)
    k1 = k1_raw if k1_raw != "Unknown" else _cmp_iv_kleene(op1, tight_l, rv1)
    if k1 == "False":
        return "False"
    k2 = k2_raw if k2_raw != "Unknown" else _cmp_iv_kleene(op2, tight_l, rv2)
    if k2 == "False":
        return "False"
    if k1 == "True" and k2 == "True":
        return "True"
    return "Unknown"


def eval_cmp(op, lhs_e, rhs_e, val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits):
    lv = eval_real(lhs_e, val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
    if lv is None:
        return "DomainError"
    rv = eval_real(rhs_e, val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
    if rv is None:
        return "DomainError"
    raw = _cmp_iv_kleene(op, lv, rv)
    if raw != "Unknown" or not use_top_ad:
        return raw
    if (op in ("le", "lt") and lhs_e["op"] == "abs") or (op in ("ge", "gt") and rhs_e["op"] == "abs"):
        if op in ("le", "lt"):
            u_e = lhs_e["arg"]
            b_e = rhs_e
            b_iv = rv
            abs_hi = lv[1]
            strict = op == "lt"
        else:
            u_e = rhs_e["arg"]
            b_e = lhs_e
            b_iv = lv
            abs_hi = rv[1]
            strict = op == "gt"
        u_sym = (-abs_hi, abs_hi)
        cmp_pos = "lt" if strict else "le"
        cmp_neg = "gt" if strict else "ge"
        d_pos = tighten_smooth_linear(u_e, b_e, False, defs_map, var_names, top_box, iv_sub(u_sym, b_iv), sqrt_bits, cmp_pos)
        if (not strict and d_pos[0] > 0) or (strict and d_pos[0] >= 0):
            return "False"
        pos_ok = (d_pos[1] < 0) if strict else (d_pos[1] <= 0)
        d_neg = tighten_smooth_linear(u_e, b_e, True, defs_map, var_names, top_box, iv_add(u_sym, b_iv), sqrt_bits, cmp_neg)
        if (not strict and d_neg[1] < 0) or (strict and d_neg[1] <= 0):
            return "False"
        neg_ok = (d_neg[0] > 0) if strict else (d_neg[0] >= 0)
        if pos_ok and neg_ok:
            return "True"
        return "Unknown"
    if (lhs_e["op"] == "abs" and lv[0] == 0) or (rhs_e["op"] == "abs" and rv[0] == 0):
        return raw
    diff = tighten_smooth_diff(lhs_e, rhs_e, defs_map, var_names, top_box, iv_sub(lv, rv), sqrt_bits, op)
    if op == "le":
        return "True" if diff[1] <= 0 else ("False" if diff[0] > 0 else "Unknown")
    if op == "lt":
        return "True" if diff[1] < 0 else ("False" if diff[0] >= 0 else "Unknown")
    if op == "ge":
        return "True" if diff[0] >= 0 else ("False" if diff[1] < 0 else "Unknown")
    if op == "gt":
        return "True" if diff[0] > 0 else ("False" if diff[1] <= 0 else "Unknown")
    if op == "eq":
        if diff[0] == 0 and diff[1] == 0:
            return "True"
        if diff[1] < 0 or diff[0] > 0:
            return "False"
        return "Unknown"
    if diff[1] < 0 or diff[0] > 0:
        return "True"
    if diff[0] == 0 and diff[1] == 0:
        return "False"
    return "Unknown"


def eval_bool(expr, val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits):
    op = expr["op"]
    if op == "bool":
        return "True" if expr["val"] else "False"
    if op == "var":
        entry = val_env.get(expr["name"])
        if entry is None or entry[0] != "Bool":
            return "DomainError"
        return entry[1]
    if op == "let":
        ext = dict(val_env)
        if expr_is_bool(expr["val"], val_env, defs_map):
            bv = eval_bool(expr["val"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
            if bv == "DomainError":
                return "DomainError"
            ext[expr["name"]] = ("Bool", bv)
        else:
            rv = eval_real(expr["val"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
            if rv is None:
                return "DomainError"
            ext[expr["name"]] = ("Real", rv)
        return eval_bool(expr["body"], ext, defs_map, var_names, top_box, False, sqrt_bits)
    if op == "call":
        d = defs_map[expr["name"]]
        cenv = {}
        for arg_e, pm in zip(expr["args"], d["params"]):
            if pm["type"] == "Bool":
                bv = eval_bool(arg_e, val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
                if bv == "DomainError":
                    return "DomainError"
                cenv[pm["name"]] = ("Bool", bv)
            else:
                rv = eval_real(arg_e, val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
                if rv is None:
                    return "DomainError"
                cenv[pm["name"]] = ("Real", rv)
        return eval_bool(d["body"], cenv, defs_map, var_names, top_box, False, sqrt_bits)
    if op in CMP_OPS:
        return eval_cmp(op, expr["lhs"], expr["rhs"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
    if op == "not":
        av = eval_bool(expr["arg"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if av == "True":
            return "False"
        if av == "False":
            return "True"
        return av
    if op == "and":
        if use_top_ad:
            fast_and = _try_eval_shared_lhs_and(expr["lhs"], expr["rhs"], val_env, defs_map, var_names, top_box, sqrt_bits)
            if fast_and is not None:
                return fast_and
        av = eval_bool(expr["lhs"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if av in ("False", "DomainError"):
            return av
        bv = eval_bool(expr["rhs"], val_env, defs_map, var_names, top_box, use_top_ad and (av == "True"), sqrt_bits)
        if av == "True":
            return bv
        if bv in ("False", "DomainError"):
            return bv
        return "Unknown"
    if op == "or":
        av = eval_bool(expr["lhs"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if av in ("True", "DomainError"):
            return av
        bv = eval_bool(expr["rhs"], val_env, defs_map, var_names, top_box, use_top_ad and (av == "False"), sqrt_bits)
        if av == "False":
            return bv
        if bv in ("True", "DomainError"):
            return bv
        return "Unknown"
    if op == "implies":
        av = eval_bool(expr["lhs"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if av == "False":
            return "True"
        if av == "DomainError":
            return "DomainError"
        bv = eval_bool(expr["rhs"], val_env, defs_map, var_names, top_box, use_top_ad and (av == "True"), sqrt_bits)
        if av == "True":
            return bv
        if bv in ("True", "DomainError"):
            return bv
        return "Unknown"
    if op == "ite":
        cv = eval_bool(expr["cond"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if cv == "DomainError":
            return "DomainError"
        if cv == "True":
            return eval_bool(expr["then"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if cv == "False":
            return eval_bool(expr["else"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        tv = eval_bool(expr["then"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if tv == "DomainError":
            return "DomainError"
        ev = eval_bool(expr["else"], val_env, defs_map, var_names, top_box, use_top_ad, sqrt_bits)
        if ev == "DomainError":
            return "DomainError"
        if tv == "True" and ev == "True":
            return "True"
        if tv == "False" and ev == "False":
            return "False"
        return "Unknown"
    return "DomainError"


def narrow_box_by_requires(req_e, defs_map, var_names, box, sqrt_bits):
    var_to_idx = {nm: idx for idx, nm in enumerate(var_names)}
    cur = list(box)

    def rec(e):
        op = e["op"]
        if op == "and":
            return rec(e["lhs"]) or rec(e["rhs"])
        if op not in CMP_OPS or op == "ne":
            return False
        lhs = e["lhs"]
        rhs = e["rhs"]
        if lhs["op"] == "var" and lhs["name"] in var_to_idx:
            v = var_to_idx[lhs["name"]]
            env = make_box_val_env(var_names, cur)
            rv = eval_real(rhs, env, defs_map, var_names, (), False, sqrt_bits)
            if rv is not None:
                nlo, nhi = cur[v]
                if op in ("ge", "gt", "eq"):
                    nlo = max(nlo, rv[0])
                if op in ("le", "lt", "eq"):
                    nhi = min(nhi, rv[1])
                if nlo > nhi:
                    return True
                cur[v] = (nlo, nhi)
        if rhs["op"] == "var" and rhs["name"] in var_to_idx:
            v = var_to_idx[rhs["name"]]
            env = make_box_val_env(var_names, cur)
            lv = eval_real(lhs, env, defs_map, var_names, (), False, sqrt_bits)
            if lv is not None:
                nlo, nhi = cur[v]
                if op in ("le", "lt", "eq"):
                    nlo = max(nlo, lv[0])
                if op in ("ge", "gt", "eq"):
                    nhi = min(nhi, lv[1])
                if nlo > nhi:
                    return True
                cur[v] = (nlo, nhi)
        return False

    empty = rec(req_e)
    return empty, tuple(cur)


def parse_box_json(raw_box, nvars):
    if not isinstance(raw_box, list) or len(raw_box) != nvars:
        return None
    out = []
    for pair in raw_box:
        if not isinstance(pair, list) or len(pair) != 2:
            return None
        lo = parse_exact_rat(pair[0])
        hi = parse_exact_rat(pair[1])
        if lo is None or hi is None or lo > hi:
            return None
        out.append((lo, hi))
    return tuple(out)


def verify_theorem(thm, defs_map, sqrt_bits):
    if not isinstance(thm, dict):
        return False, 0, 0, "theorem entry must be an object"
    tname = thm.get("name")
    if not is_ident(tname):
        return False, 0, 0, f"invalid theorem name '{tname}'"
    vars_raw = thm.get("vars")
    if not isinstance(vars_raw, list):
        return False, 0, 0, "missing 'vars' list"
    var_names = []
    seen_vars = set()
    declared_box = []
    for vd in vars_raw:
        if not isinstance(vd, dict):
            return False, 0, 0, "malformed var domain entry"
        vnm = vd.get("name")
        lo = parse_exact_rat(vd.get("lo"))
        hi = parse_exact_rat(vd.get("hi"))
        if not is_ident(vnm) or vnm in seen_vars or lo is None or hi is None or lo > hi:
            return False, 0, 0, f"invalid domain declaration for '{vnm}'"
        seen_vars.add(vnm)
        var_names.append(vnm)
        declared_box.append((lo, hi))
    declared_box = tuple(declared_box)
    nvars = len(var_names)

    tenv = {vnm: "Real" for vnm in var_names}
    req_e = thm.get("requires")
    ens_e = thm.get("ensures")
    rty, err = typecheck_expr(req_e, tenv, defs_map)
    if rty != "Bool":
        return False, 0, 0, f"invalid requires expression: {err or 'not Bool'}"
    ety, err = typecheck_expr(ens_e, tenv, defs_map)
    if ety != "Bool":
        return False, 0, 0, f"invalid ensures expression: {err or 'not Bool'}"

    nodes = thm.get("nodes")
    root_id = thm.get("root")
    if not isinstance(nodes, list) or len(nodes) == 0:
        return False, 0, 0, "missing or empty certificate nodes array"
    if not is_int(root_id) or root_id < 0 or root_id >= len(nodes):
        return False, 0, 0, f"invalid root node index {root_id}"

    parsed_nodes = []
    for idx, nd in enumerate(nodes):
        if not isinstance(nd, dict) or not is_int(nd.get("id")) or nd["id"] != idx:
            return False, 0, 0, f"certificate node {idx} has mismatched or missing id"
        kind = nd.get("kind")
        if kind not in ("Split", "VerifiedLeaf", "PrunedLeaf"):
            return False, 0, 0, f"node {idx}: unknown certificate kind '{kind}'"
        bx = parse_box_json(nd.get("box"), nvars)
        if bx is None:
            return False, 0, 0, f"node {idx}: malformed or inverted interval box"
        parsed_nodes.append((kind, bx, nd))

    trivial_true_req = req_e.get("op") == "bool" and req_e.get("val") is True
    visited = set()
    stats = [0, 0]

    pending = [(root_id, declared_box)]

    def check_node(nid, expected_box):
        if not is_int(nid) or nid < 0 or nid >= len(parsed_nodes):
            return False, f"child node index {nid} out of range"
        if nid in visited:
            return False, f"node {nid}: cycle or shared DAG node in subdivision tree"
        visited.add(nid)
        kind, bx, raw_nd = parsed_nodes[nid]
        if bx != expected_box:
            return False, f"node {nid}: box does not match parent partition"
        stats[0] += 1
        if kind == "Split":
            v = raw_nd.get("var")
            mid = parse_exact_rat(raw_nd.get("mid"))
            lid = raw_nd.get("left")
            rid = raw_nd.get("right")
            if not is_int(v) or v < 0 or v >= nvars:
                return False, f"node {nid}: invalid split var index '{v}'"
            blo, bhi = expected_box[v]
            if mid is None or not (blo < mid < bhi):
                return False, f"node {nid}: split midpoint not strictly inside parent interval"
            left_box = expected_box[:v] + ((blo, mid),) + expected_box[v + 1 :]
            right_box = expected_box[:v] + ((mid, bhi),) + expected_box[v + 1 :]
            pending.append((rid, right_box))
            pending.append((lid, left_box))
            return True, ""
        if any(k in raw_nd for k in ("var", "mid", "left", "right")):
            return False, f"node {nid}: leaf node cannot carry split fields"
        stats[1] += 1
        if kind == "PrunedLeaf":
            venv = make_box_val_env(var_names, expected_box)
            rk = eval_bool(req_e, venv, defs_map, var_names, expected_box, True, sqrt_bits)
            if rk == "False":
                return True, ""
            if rk != "DomainError":
                emp, _ = narrow_box_by_requires(req_e, defs_map, var_names, expected_box, sqrt_bits)
                if emp:
                    return True, ""
            return False, f"node {nid}: PrunedLeaf requires evaluated to {rk}, expected False"
        if trivial_true_req:
            nenv = make_box_val_env(var_names, expected_box)
            ek = eval_bool(ens_e, nenv, defs_map, var_names, expected_box, True, sqrt_bits)
            if ek != "True":
                return False, f"node {nid}: VerifiedLeaf ensures evaluated to {ek}, expected True"
            return True, ""
        venv = make_box_val_env(var_names, expected_box)
        rk = eval_bool(req_e, venv, defs_map, var_names, expected_box, True, sqrt_bits)
        if rk == "DomainError":
            return False, f"node {nid}: VerifiedLeaf requires has potential DomainError"
        emp, narrowed_box = narrow_box_by_requires(req_e, defs_map, var_names, expected_box, sqrt_bits)
        if emp:
            return True, ""
        nenv = make_box_val_env(var_names, narrowed_box)
        ek = eval_bool(ens_e, nenv, defs_map, var_names, narrowed_box, True, sqrt_bits)
        if ek != "True":
            return False, f"node {nid}: VerifiedLeaf ensures evaluated to {ek}, expected True"
        return True, ""

    while pending:
        ok, err = check_node(*pending.pop())
        if not ok:
            return False, stats[0], stats[1], err
    if len(visited) != len(parsed_nodes):
        return False, stats[0], stats[1], "unreachable unverified nodes present in certificate"
    return True, stats[0], stats[1], ""


def verify_cert_doc(doc: dict) -> tuple[bool, str]:
    if not isinstance(doc, dict):
        return False, "FAIL: root JSON value must be an object"
    if doc.get("format") != "koto-num-cert-v1":
        return False, "FAIL: unsupported or missing certificate format (expected 'koto-num-cert-v1')"
    mod_name = doc.get("module")
    if not is_ident(mod_name):
        return False, "FAIL: missing or invalid module name in certificate JSON"
    sqrt_bits = doc.get("sqrt_precision_bits")
    if not is_int(sqrt_bits) or sqrt_bits < 16 or sqrt_bits > 512:
        return False, "FAIL: invalid sqrt_precision_bits in certificate JSON"
    defs_map, err_defs = validate_defs(doc.get("defs"))
    if defs_map is None:
        return False, f"FAIL: {err_defs}"
    declared = doc.get("declared_theorems")
    if not is_int(declared) or declared < 0:
        return False, "FAIL: missing or invalid declared_theorems in certificate JSON"
    theorems = doc.get("theorems")
    if not isinstance(theorems, list):
        return False, "FAIL: missing theorems array in certificate JSON"
    if len(theorems) != declared:
        return (
            False,
            f"FAIL: theorem count mismatch: declared_theorems={declared}, certificates={len(theorems)}",
        )

    lines = [f"numeric: {mod_name} ({len(theorems)} interval theorem certificates)"]
    all_ok = True
    first_err = ""
    total_nodes = 0
    total_leaves = 0
    seen_names = set()
    for thm in theorems:
        tname = thm.get("name", "<unnamed>") if isinstance(thm, dict) else "<invalid>"
        if isinstance(tname, str) and tname in seen_names:
            all_ok = False
            if not first_err:
                first_err = f"{tname}: duplicate theorem certificate"
            lines.append(f"  FAIL  {tname}  (duplicate theorem certificate)")
            continue
        if isinstance(tname, str):
            seen_names.add(tname)
        ok, n_nodes, n_leaves, err = verify_theorem(thm, defs_map, sqrt_bits)
        total_nodes += n_nodes
        total_leaves += n_leaves
        if ok:
            lines.append(f"  PASS  {tname}  (nodes={n_nodes}, leaves={n_leaves})")
        else:
            all_ok = False
            if not first_err:
                first_err = f"{tname}: {err}"
            lines.append(f"  FAIL  {tname}  ({err})")

    status = "ALL CERTIFICATES VERIFIED" if all_ok else "CERTIFICATE VERIFICATION FAILED"
    lines.append(f"summary: {status} (nodes={total_nodes}, leaves={total_leaves})")
    report = "\n".join(lines)
    if all_ok:
        return True, f"ok\n{report}"
    return False, f"FAIL: {first_err}\n{report}"


def load_cert_json(path):
    def checked_object(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs):
            raise ValueError("duplicate JSON object key")
        return obj

    def invalid_constant(token):
        raise ValueError(f"invalid JSON number: {token}")

    if path == "-":
        raw = sys.stdin.buffer.read().decode("utf-8")
    else:
        with open(path, "r", encoding="utf-8") as fh:
            raw = fh.read()
    doc = json.loads(raw, object_pairs_hook=checked_object, parse_constant=invalid_constant)
    if "\\u" in raw:
        pending = [doc]
        while pending:
            value = pending.pop()
            if isinstance(value, str):
                value.encode("utf-8")
            elif isinstance(value, dict):
                pending.extend(value)
                pending.extend(value.values())
            elif isinstance(value, list):
                pending.extend(value)
    return doc


def main():
    if len(sys.argv) > 2:
        print("usage: verify_num.py [cert.json | -]", file=sys.stderr)
        return 2
    try:
        doc = load_cert_json(sys.argv[1] if len(sys.argv) == 2 else "-")
    except (OSError, ValueError, RecursionError) as exc:
        print(f"error: cannot read certificate: {exc}", file=sys.stderr)
        return 1

    ok, msg = verify_cert_doc(doc)
    if "\n" in msg:
        _, report = msg.split("\n", 1)
        print(report)
    else:
        err_body = msg[6:] if msg.startswith("FAIL: ") else msg
        print(f"error: {err_body}", file=sys.stderr)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
