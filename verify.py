#!/usr/bin/env python3
"""
Independent Zero-Dependency Exact-Rational Verifier (python3 -B -O verify.py)
for EftGrav4DStripped1Loop (Zero-E_IR 1-Loop 4D Gravitational Positivity Bounds).

Properties enforced:
  - 100% Python stdlib only (NO numpy, NO scipy, NO mpmath, NO sympy).
  - ZERO bare `assert` statements (all checks raise VerificationError even under `python3 -B -O`).
  - ZERO floating-point arithmetic in ANY verification gate (100% exact `Fraction` / `int`).
  - Strict JSON loader rejecting duplicate keys and NaN/Infinity tokens.
  - Independent exact-rational reconstruction of:
      * Exact polynomial g(u), boundary conditions, moments, and bound ratios (C_phi / zeta),
      * Region I (all low spins, continuous mass x, Jacobi / Phi_m enclosures, floor enclosure,
        contiguous tiling, and exact 1D scaled Bernstein positivity),
      * Region II (exact Sturm-Liouville double-IBP bounds + exact FixedIV outward-rounded
        interval arithmetic for STU + exact bivariate Bernstein max-slice for FRS, ZERO E_IR!),
      * Region III (exact 2D polynomial reconstruction, exact tail error bounds eps_III,
        floor enclosure, column compression, contiguous domain tiling, and exact 2D scaled Bernstein),
      * Comment-stripped structural JSON <-> Lean 4.36.0 synchronization audit + zero-sorry /
        zero-native_decide / zero-E_IR-field check across every Lean module.
"""
import json
import math
import os
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

RUN_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(RUN_DIR, "certs")
LEAN_DIR = os.path.join(RUN_DIR, "lean", "EftGrav4DStripped1Loop")


class VerificationError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise VerificationError(msg)


def require_int(val, label, min_val=None):
    check(type(val) is int, f"{label}: expected exact int, got {type(val).__name__} ({val!r})")
    if min_val is not None:
        check(val >= min_val, f"{label}: expected >= {min_val}, got {val}")
    return val


def require_int_list(xs, label):
    check(isinstance(xs, list), f"{label}: expected list")
    for idx, v in enumerate(xs):
        check(type(v) is int, f"{label}[{idx}]: expected exact int, got {type(v).__name__}")
    return xs


def require_int_matrix(mat, label):
    check(isinstance(mat, list) and len(mat) >= 1, f"{label}: expected non-empty matrix")
    for r_idx, row in enumerate(mat):
        check(isinstance(row, list) and len(row) >= 1, f"{label}[{r_idx}]: expected non-empty row")
        for c_idx, v in enumerate(row):
            check(type(v) is int, f"{label}[{r_idx}][{c_idx}]: expected exact int, got {type(v).__name__}")
    return mat


# =====================================================================
# Strict JSON Loader (rejects duplicate keys, NaN/Inf, and ALL floats!)
# =====================================================================
def _no_dup_pairs(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise VerificationError(f"Duplicate JSON key detected: {k!r}")
        obj[k] = v
    return obj


def _reject_const(tok):
    raise VerificationError(f"Forbidden JSON constant detected: {tok!r}")


def _reject_float(tok):
    raise VerificationError(f"Forbidden JSON float detected: {tok!r}")


def _audit_json_types(obj, path="$"):
    if isinstance(obj, float):
        raise VerificationError(f"Forbidden float at {path}")
    if isinstance(obj, bool):
        if not path.endswith(".kill_u2"):
            raise VerificationError(f"Forbidden bool outside kill_u2 at {path}")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            _audit_json_types(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _audit_json_types(v, f"{path}[{i}]")


def load_json_strict(path):
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(
            f,
            object_pairs_hook=_no_dup_pairs,
            parse_constant=_reject_const,
            parse_float=_reject_float,
        )
    _audit_json_types(data)
    return data


def parse_q(pair, label="Q"):
    check(isinstance(pair, list) and len(pair) == 2, f"{label}: expected [num, den], got {pair!r}")
    num, den = pair
    check(type(num) is int, f"{label}: num not exact int")
    check(type(den) is int and den > 0, f"{label}: den not pos exact int")
    return Fraction(num, den)


# =====================================================================
# Exact Polynomial, Bernstein, and Fixed-Point Interval Primitives
# =====================================================================
def pascal_row(n):
    row = [1]
    for _ in range(n):
        row = [1] + [row[i] + row[i + 1] for i in range(len(row) - 1)] + [1]
    return row


def poly1_add(p, q):
    n = max(len(p), len(q))
    out = [Fraction(0)] * n
    for i, v in enumerate(p):
        out[i] += v
    for i, v in enumerate(q):
        out[i] += v
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly1_mul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly1_pow(p, n):
    res = [Fraction(1)]
    for _ in range(n):
        res = poly1_mul(res, p)
    return res


def poly1_shift_scale(p, a, b):
    h = b - a
    d = len(p) - 1
    out = [Fraction(0)] * (d + 1)
    lin_pow = [Fraction(1)]
    for k, ck in enumerate(p):
        if ck != 0:
            for j, lj in enumerate(lin_pow):
                out[j] += ck * lj
        if k < d:
            lin_pow = poly1_mul(lin_pow, [a, h])
    return out


def poly1_moment(p_u, power):
    return sum(c / Fraction(i + power + 1) for i, c in enumerate(p_u))


def int_abs_poly_u_pow(poly_u, p_pow, nsub=16):
    tot = Fraction(0)
    for j in range(nsub):
        a, b = Fraction(j, nsub), Fraction(j + 1, nsub)
        sh = poly1_shift_scale(poly_u, (a + b) / 2, b)
        M = sum(abs(c) for c in sh)
        tot += M * (b ** (p_pow + 1) - a ** (p_pow + 1)) / Fraction(p_pow + 1)
    return tot


def poly2_trim(M):
    out = [list(r) for r in M]
    while len(out) > 1 and all(v == 0 for v in out[-1]):
        out.pop()
    max_c = 0
    for r in out:
        for j in range(len(r) - 1, -1, -1):
            if r[j] != 0:
                if j > max_c:
                    max_c = j
                break
    return [r[: max_c + 1] + [Fraction(0)] * max(0, max_c + 1 - len(r)) for r in out]


def poly2_add(A, B):
    nu = max(len(A), len(B))
    nt = max(len(A[0]), len(B[0]))
    C = [[Fraction(0)] * nt for _ in range(nu)]
    for i, r in enumerate(A):
        for j, v in enumerate(r):
            C[i][j] += v
    for i, r in enumerate(B):
        for j, v in enumerate(r):
            C[i][j] += v
    return poly2_trim(C)


def poly2_scale(c, A):
    return [[c * v for v in r] for r in A]


def poly2_mul(A, B):
    nu = len(A) + len(B) - 1
    nt = len(A[0]) + len(B[0]) - 1
    C = [[Fraction(0)] * nt for _ in range(nu)]
    for i1, r1 in enumerate(A):
        for j1, v1 in enumerate(r1):
            if v1 == 0:
                continue
            for i2, r2 in enumerate(B):
                for j2, v2 in enumerate(r2):
                    if v2 != 0:
                        C[i1 + i2][j1 + j2] += v1 * v2
    return poly2_trim(C)


def poly2_pow(A, n):
    res = [[Fraction(1)]]
    for _ in range(n):
        res = poly2_mul(res, A)
    return res


def poly2_diff_u(A):
    if len(A) <= 1:
        return [[Fraction(0)]]
    return poly2_trim([[Fraction(i) * v for v in A[i]] for i in range(1, len(A))])


def poly2_div_u(A):
    check(all(v == 0 for v in A[0]), "poly2 not divisible by u")
    return poly2_trim(A[1:]) if len(A) > 1 else [[Fraction(0)]]


def poly2_shift_scale(M, x0, x1, y0, y1):
    dx = len(M) - 1
    dy = len(M[0]) - 1
    M1 = [poly1_shift_scale(row, y0, y1) for row in M]
    cols = [[M1[i][j] for i in range(dx + 1)] for j in range(dy + 1)]
    cols_sh = [poly1_shift_scale(col, x0, x1) for col in cols]
    return [[cols_sh[j][i] for j in range(dy + 1)] for i in range(dx + 1)]


def to_scaled_bernstein_1d(coeffs):
    if len(coeffs) == 1:
        return [coeffs[0]]
    bs = to_scaled_bernstein_1d(coeffs[1:])
    pr = pascal_row(len(coeffs) - 1)
    c = coeffs[0]
    return [c * pr[0]] + [c * pr[i] + bs[i - 1] for i in range(1, len(coeffs))]


def elevate_scaled_bernstein_1d(sb, extra):
    cur = list(sb)
    for _ in range(extra):
        nxt = [cur[0]]
        for i in range(1, len(cur)):
            nxt.append(cur[i] + cur[i - 1])
        nxt.append(cur[-1])
        cur = nxt
    return cur


def check_sb_1d(poly_int, extra=0):
    check(len(poly_int) >= 1, "Empty 1D poly")
    check(all(isinstance(v, int) and not isinstance(v, bool) for v in poly_int), "Non-int 1D poly coeff")
    sb = elevate_scaled_bernstein_1d(to_scaled_bernstein_1d(poly_int), extra)
    return all(v >= 0 for v in sb)


def check_sb_2d(mat_int):
    check(len(mat_int) >= 1 and len(mat_int[0]) >= 1, "Empty 2D matrix")
    dx = len(mat_int) - 1
    dy = len(mat_int[0]) - 1
    for row in mat_int:
        check(len(row) == dy + 1, "Ragged 2D matrix")
        check(all(isinstance(v, int) and not isinstance(v, bool) for v in row), "Non-int 2D coeff")
    sb_rows = [to_scaled_bernstein_1d(row) for row in mat_int]
    for q in range(dy + 1):
        col = [sb_rows[i][q] for i in range(dx + 1)]
        sb_col = to_scaled_bernstein_1d(col)
        if min(sb_col) < 0:
            return False
    return True


def compress_cols_2d(ds, mat_int):
    require_int(ds, "compress_cols_2d.ds", min_val=0)
    require_int_matrix(mat_int, "compress_cols_2d.mat_int")
    out = []
    for row in mat_int:
        check(ds < len(row), f"compress_cols_2d: ds={ds} >= row length {len(row)}")
        head = list(row[: ds + 1])
        tail_neg = sum(v for v in row[ds + 1 :] if v < 0)
        head[0] += tail_neg
        out.append(head)
    return out


def poly2_bernstein_max_abs(M, x0, x1, y0, y1):
    sub = poly2_shift_scale(M, x0, x1, y0, y1)
    dx = len(sub) - 1
    dy = len(sub[0]) - 1
    B1 = [to_scaled_bernstein_1d(row) for row in sub]
    pr_x = pascal_row(dx)
    pr_y = pascal_row(dy)
    mx = Fraction(0)
    for q in range(dy + 1):
        col = [B1[i][q] for i in range(dx + 1)]
        sb_col = to_scaled_bernstein_1d(col)
        for i, val in enumerate(sb_col):
            av = abs(val) / Fraction(pr_x[i] * pr_y[q])
            if av > mx:
                mx = av
    return mx


def verify_1d_intervals(poly_frac, ints, dom_lo, dom_hi, label):
    check(isinstance(ints, list) and len(ints) >= 1, f"{label}: empty intervals")
    d = len(poly_frac) - 1
    d_poly = 1
    for c in poly_frac:
        d_poly = math.lcm(d_poly, c.denominator)
    p_base = [int(c * d_poly) for c in poly_frac]
    prev_b = dom_lo
    for idx, it in enumerate(ints):
        a = parse_q(it["a"], f"{label}[{idx}].a")
        b = parse_q(it["b"], f"{label}[{idx}].b")
        scale = require_int(it["scale"], f"{label}[{idx}].scale", min_val=1)
        extra = require_int(it["extra"], f"{label}[{idx}].extra", min_val=0)
        p_int = require_int_list(it["poly"], f"{label}[{idx}].poly")
        check(a == prev_b, f"{label}[{idx}]: tiling gap {prev_b} != {a}")
        check(a < b, f"{label}[{idx}]: non-increasing interval [{a}, {b}]")
        check(len(p_int) == d + 1, f"{label}[{idx}]: degree mismatch {len(p_int)} vs {d + 1}")
        # Exact integer-cleared shift-scale check: p_int[k] / scale <= sub[k]
        ab_den = math.lcm(a.denominator, b.denominator)
        a_num = int(a * ab_den)
        h_num = int((b - a) * ab_den)
        D_tot = d_poly * (ab_den ** d)
        buf = [p_base[i] * (ab_den ** (d - i)) for i in range(d + 1)]
        for i in range(d):
            for k in range(d - 1, i - 1, -1):
                buf[k] += buf[k + 1] * a_num
        hp = 1
        for k in range(d + 1):
            check(p_int[k] * D_tot <= buf[k] * hp * scale, f"{label}[{idx}]: floor enclosure violated at k={k}")
            hp *= h_num
        check(check_sb_1d(p_int, extra), f"{label}[{idx}]: 1D scaled Bernstein FAILED")
        prev_b = b
    check(prev_b == dom_hi, f"{label}: tiling ends at {prev_b} != {dom_hi}")


def verify_2d_boxes(mat_frac, boxes, X_max, s_max, label, X_min=Fraction(0)):
    check(isinstance(boxes, list) and len(boxes) >= 1, f"{label}: empty boxes")
    prev_x = X_min
    dx_exp = len(mat_frac) - 1
    dy_exp = len(mat_frac[0]) - 1
    # Pre-scale columns by s_max^j ONCE and clear denominators into exact ints (100% exact, zero floats!)
    s_pows = [s_max ** j for j in range(dy_exp + 1)]
    M1 = [[mat_frac[i][j] * s_pows[j] for j in range(dy_exp + 1)] for i in range(dx_exp + 1)]
    col_den = []
    col_int = []
    for j in range(dy_exp + 1):
        d_j = 1
        for i in range(dx_exp + 1):
            d_j = math.lcm(d_j, M1[i][j].denominator)
        col_den.append(d_j)
        col_int.append([int(M1[i][j] * d_j) for i in range(dx_exp + 1)])

    for bi, bx in enumerate(boxes):
        x0 = parse_q(bx["x0"], f"{label}[{bi}].x0")
        x1 = parse_q(bx["x1"], f"{label}[{bi}].x1")
        s0 = parse_q(bx["s0"], f"{label}[{bi}].s0")
        s1 = parse_q(bx["s1"], f"{label}[{bi}].s1")
        scale = require_int(bx["scale"], f"{label}[{bi}].scale", min_val=1)
        dy_c = require_int(bx["dy_comp"], f"{label}[{bi}].dy_comp", min_val=0)
        A_int = require_int_matrix(bx["A_int"], f"{label}[{bi}].A_int")
        A_comp = require_int_matrix(bx["A_int_comp"], f"{label}[{bi}].A_int_comp")
        check(x0 == prev_x and x0 < x1, f"{label}[{bi}]: bad x tiling [{x0}, {x1}] after {prev_x}")
        check(s0 == 0 and s1 == s_max, f"{label}[{bi}]: bad s domain [{s0}, {s1}] vs [0, {s_max}]")
        check(len(A_int) == dx_exp + 1 and all(len(row) == dy_exp + 1 for row in A_int), f"{label}[{bi}]: A_int shape mismatch")
        check(dy_c <= dy_exp, f"{label}[{bi}]: dy_comp={dy_c} > dy_exp={dy_exp}")
        # Exact integer verification of floor enclosure: A_int[i][j] / scale <= sub[i][j]
        ab_den = math.lcm(x0.denominator, x1.denominator)
        a_num = int(x0 * ab_den)
        h_num = int((x1 - x0) * ab_den)
        for j in range(dy_exp + 1):
            d_j = col_den[j]
            D_tot = d_j * (ab_den ** dx_exp)
            b = [col_int[j][i] * (ab_den ** (dx_exp - i)) for i in range(dx_exp + 1)]
            for i in range(dx_exp):
                for k in range(dx_exp - 1, i - 1, -1):
                    b[k] += b[k + 1] * a_num
            hp = 1
            for i in range(dx_exp + 1):
                # Sound floor enclosure check: A_int[i][j] * D_tot <= b[i] * hp * scale
                check(A_int[i][j] * D_tot <= b[i] * hp * scale, f"{label}[{bi}]: 2D floor enclosure violated at ({i},{j})")
                hp *= h_num
        expected_comp = compress_cols_2d(dy_c, A_int)
        check(A_comp == expected_comp, f"{label}[{bi}]: A_int_comp does not match column compression of A_int")
        check(check_sb_2d(A_comp), f"{label}[{bi}]: 2D scaled Bernstein FAILED")
        prev_x = x1
    check(prev_x == X_max, f"{label}: 2D tiling ends at {prev_x} != {X_max}")


# =====================================================================
# Exact Fixed-Point Outward-Rounded Interval Arithmetic (for STU Reg II)
# =====================================================================
IV_SCALE = 10**12


def _div_floor(a, b):
    return a // b


def _div_ceil(a, b):
    return -((-a) // b)


class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None, _raw=False):
        if _raw:
            check(type(lo) is int and type(hi) is int and lo <= hi, f"Invalid raw IV [{lo!r}, {hi!r}]")
            self.lo = lo
            self.hi = hi
            return
        if hi is None:
            hi = lo
        if isinstance(lo, Fraction):
            lo_i = _div_floor(lo.numerator * IV_SCALE, lo.denominator)
        elif type(lo) is int:
            lo_i = lo * IV_SCALE
        else:
            raise VerificationError(f"IV.lo must be exact int or Fraction, got {type(lo).__name__}")
        if isinstance(hi, Fraction):
            hi_i = _div_ceil(hi.numerator * IV_SCALE, hi.denominator)
        elif type(hi) is int:
            hi_i = hi * IV_SCALE
        else:
            raise VerificationError(f"IV.hi must be exact int or Fraction, got {type(hi).__name__}")
        check(lo_i <= hi_i, f"Invalid IV [{lo_i}, {hi_i}]")
        self.lo = lo_i
        self.hi = hi_i

    def __add__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(self.lo + o.lo, self.hi + o.hi, _raw=True)

    def __sub__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(self.lo - o.hi, self.hi - o.lo, _raw=True)

    def __neg__(self):
        return IV(-self.hi, -self.lo, _raw=True)

    def __mul__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        p1, p2, p3, p4 = a * c, a * d, b * c, b * d
        return IV(_div_floor(min(p1, p2, p3, p4), IV_SCALE), _div_ceil(max(p1, p2, p3, p4), IV_SCALE), _raw=True)

    def __truediv__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        check(not (o.lo <= 0 <= o.hi), "Interval div across 0")
        if o.lo > 0:
            a, b, c, d = self.lo, self.hi, o.lo, o.hi
            return IV(
                min(_div_floor(a * IV_SCALE, c), _div_floor(a * IV_SCALE, d), _div_floor(b * IV_SCALE, c), _div_floor(b * IV_SCALE, d)),
                max(_div_ceil(a * IV_SCALE, c), _div_ceil(a * IV_SCALE, d), _div_ceil(b * IV_SCALE, c), _div_ceil(b * IV_SCALE, d)),
                _raw=True,
            )
        return (-self) / (-o)

    def abs_max(self):
        return Fraction(max(abs(self.lo), abs(self.hi)), IV_SCALE)


def iv_sqrt(x):
    check(x.lo >= 0, "sqrt of negative IV")
    lo_n = math.isqrt(x.lo * IV_SCALE)
    hi_n = math.isqrt(x.hi * IV_SCALE)
    if hi_n * hi_n < x.hi * IV_SCALE:
        hi_n += 1
    return IV(lo_n, hi_n, _raw=True)


def iv_fourth_root_lo(q, prec=10**6):
    n = math.isqrt(math.isqrt((q.numerator * (prec ** 4)) // q.denominator))
    f = Fraction(n, prec)
    while f ** 4 > q:
        n -= 1
        f = Fraction(n, prec)
    return f


class Jet2:
    __slots__ = ("v0", "v1", "v2")

    def __init__(self, v0, v1=None, v2=None):
        self.v0 = v0 if isinstance(v0, IV) else IV(v0)
        self.v1 = v1 if isinstance(v1, IV) else IV(0 if v1 is None else v1)
        self.v2 = v2 if isinstance(v2, IV) else IV(0 if v2 is None else v2)

    def __add__(self, o):
        o = o if isinstance(o, Jet2) else Jet2(o)
        return Jet2(self.v0 + o.v0, self.v1 + o.v1, self.v2 + o.v2)

    def __sub__(self, o):
        o = o if isinstance(o, Jet2) else Jet2(o)
        return Jet2(self.v0 - o.v0, self.v1 - o.v1, self.v2 - o.v2)

    def __mul__(self, o):
        o = o if isinstance(o, Jet2) else Jet2(o)
        return Jet2(
            self.v0 * o.v0,
            self.v1 * o.v0 + self.v0 * o.v1,
            self.v2 * o.v0 + IV(2) * self.v1 * o.v1 + self.v0 * o.v2,
        )

    def __truediv__(self, o):
        o = o if isinstance(o, Jet2) else Jet2(o)
        inv0 = IV(1) / o.v0
        q0 = self.v0 * inv0
        q1 = (self.v1 - q0 * o.v1) * inv0
        q2 = (self.v2 - IV(2) * q1 * o.v1 - q0 * o.v2) * inv0
        return Jet2(q0, q1, q2)


def jet2_sqrt(j):
    s0 = iv_sqrt(j.v0)
    s1 = j.v1 / (IV(2) * s0)
    s2 = (j.v2 - IV(2) * s1 * s1) / (IV(2) * s0)
    return Jet2(s0, s1, s2)


# =====================================================================
# Verifier 1: 2603.15755 Fixed-t Stripped 1-Loop Certificates (5 sectors)
# =====================================================================
def exact_jacobi_z_coeffs(J, beta):
    h = beta // 2
    n = J - h
    coeffs = []
    num, den = 1, 1
    for k in range(n + 1):
        if k > 0:
            num *= -(n - k + 1) * (n + beta + k)
            den *= k * k
        coeffs.append(Fraction(num, den))
    return coeffs


def exact_frs_ibp(g_u, p_H, beta):
    Q = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)], [Fraction(0), Fraction(-1)]]
    H = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)], [Fraction(0), Fraction(-1, 2)]]
    H_u = poly2_diff_u(H)
    u_2d = [[Fraction(0)], [Fraction(1)]]
    x_2d = [[Fraction(0), Fraction(1)]]

    def sl_step(F_num, p):
        FoU = poly2_div_u(F_num)
        dFoU_num = poly2_add(poly2_mul(poly2_diff_u(FoU), H), poly2_scale(Fraction(-p), poly2_mul(FoU, H_u)))
        inner_num = poly2_add(
            poly2_mul(poly2_mul(u_2d, Q), dFoU_num),
            poly2_scale(Fraction(2 * beta), poly2_mul(poly2_mul(u_2d, x_2d), poly2_mul(F_num, H))),
        )
        G_num = poly2_scale(
            Fraction(-1),
            poly2_add(poly2_mul(poly2_diff_u(inner_num), H), poly2_scale(Fraction(-(p + 1)), poly2_mul(inner_num, H_u))),
        )
        return G_num, p + 2

    W1_num, p1 = sl_step([[c] for c in g_u], p_H)
    check(len(W1_num[0]) == 1 or all(v == 0 for v in W1_num[0][1:]), "W1(0, x) depends on x")
    w0 = W1_num[0][0]
    om_u2_sq = [[Fraction(1)], [Fraction(0)], [Fraction(-2)], [Fraction(0)], [Fraction(1)]]
    R1_num = poly2_add(W1_num, poly2_scale(-w0, poly2_mul(om_u2_sq, poly2_mul(poly2_pow(Q, beta), poly2_pow(H, p1)))))
    for j in range(len(R1_num[0])):
        check(sum(R1_num[i][j] for i in range(len(R1_num))) == 0, f"R1(1,x) != 0 at x^{j}")
        check(sum(Fraction(i) * R1_num[i][j] for i in range(1, len(R1_num))) == 0, f"R1'(1,x) != 0 at x^{j}")
    W2_num, p2 = sl_step(R1_num, p1)
    u_2m3u2 = [[Fraction(0)], [Fraction(2)], [Fraction(0)], [Fraction(-3)]]
    d_lead = poly2_diff_u(poly2_mul(u_2m3u2, poly2_pow(Q, beta + 1)))
    N2_num = poly2_add(W2_num, poly2_scale(w0, poly2_mul(d_lead, poly2_pow(H, p2))))
    return w0, N2_num, p2


EXPECTED_FRS_SECTORS = {
    "cert_stripped_scalar_fixedt.json": {
        "p_H": 3, "n_sub": 1, "h_list": [0], "kill_u2": False,
        "sector": "stripped_scalar_fixedt", "paper": "arXiv:2603.15755",
    },
    "cert_stripped_photon_1loop.json": {
        "p_H": 1, "n_sub": 0, "h_list": [0, 2], "kill_u2": False,
        "sector": "stripped_photon_1loop", "paper": "arXiv:2603.15755",
    },
    "cert_stripped_grav4h_1loop.json": {
        "p_H": 1, "n_sub": 0, "h_list": [0, 4], "kill_u2": False,
        "sector": "stripped_grav4h_1loop", "paper": "arXiv:2603.15755",
    },
    "cert_stripped_photon_1loop_imp.json": {
        "p_H": 1, "n_sub": 0, "h_list": [0, 2], "kill_u2": True,
        "sector": "stripped_photon_1loop_imp", "paper": "arXiv:2603.15755",
    },
    "cert_stripped_grav4h_1loop_imp.json": {
        "p_H": 1, "n_sub": 0, "h_list": [0, 4], "kill_u2": True,
        "sector": "stripped_grav4h_1loop_imp", "paper": "arXiv:2603.15755",
    },
}


def verify_frs_cert(cert_path, expected_spec=None):
    name = os.path.basename(cert_path)
    d = load_json_strict(cert_path)
    if expected_spec is None and name in EXPECTED_FRS_SECTORS:
        expected_spec = EXPECTED_FRS_SECTORS[name]
    check(require_int(d["E_IR"], f"{name}.E_IR") == 0, f"{name}: E_IR != 0")
    x_max = parse_q(d["x_max"], f"{name}.x_max")
    check(x_max == Fraction(1, 10), f"{name}: unexpected x_max={x_max}")
    p_H = require_int(d["p_H"], f"{name}.p_H", min_val=1)
    check(p_H in (1, 3), f"{name}: unsupported p_H={p_H}")
    n_sub = require_int(d["n_sub"], f"{name}.n_sub", min_val=0)
    check(isinstance(d["sector"], str) and len(d["sector"]) > 0, f"{name}: invalid sector metadata")
    check(d["paper"] == "arXiv:2603.15755", f"{name}: unexpected paper={d['paper']!r}")
    h_list = d["h_list"]
    check(isinstance(h_list, list) and len(h_list) >= 1, f"{name}: empty or invalid h_list")
    for idx, h_val in enumerate(h_list):
        require_int(h_val, f"{name}.h_list[{idx}]")
        check(h_val in (0, 2, 4), f"{name}: unsupported helicity h={h_val}")
    check(len(set(h_list)) == len(h_list), f"{name}: duplicate entries in h_list")
    kill_u2 = d["kill_u2"]
    check(type(kill_u2) is bool, f"{name}: kill_u2 must be bool")
    if expected_spec is not None:
        check(p_H == expected_spec["p_H"], f"{name}: p_H={p_H} != expected {expected_spec['p_H']}")
        check(n_sub == expected_spec["n_sub"], f"{name}: n_sub={n_sub} != expected {expected_spec['n_sub']}")
        check(h_list == expected_spec["h_list"], f"{name}: h_list={h_list} != expected {expected_spec['h_list']}")
        check(kill_u2 is expected_spec["kill_u2"], f"{name}: kill_u2={kill_u2} != expected {expected_spec['kill_u2']}")
        check(d["sector"] == expected_spec["sector"], f"{name}: sector={d['sector']!r} != expected {expected_spec['sector']!r}")
        check(d["paper"] == expected_spec["paper"], f"{name}: paper={d['paper']!r} != expected {expected_spec['paper']!r}")
    check(2 * n_sub + 1 == p_H, f"{name}: n_sub={n_sub} inconsistent with p_H={p_H}")
    J0 = require_int(d["J0"], f"{name}.J0", min_val=2)
    check(J0 % 2 == 0, f"{name}: J0={J0} must be even")
    if any(h_val in (2, 4) for h_val in h_list):
        check(J0 >= 48, f"{name}: J0={J0} < 48 required for beta in {{4, 8}} bump envelopes")
    M_H = require_int(d["M_H_reg1"], f"{name}.M_H_reg1", min_val=1)
    expected_ch_keys = {f"beta{2 * h_ch}" for h_ch in h_list}
    check(set(d["reg1"].keys()) == expected_ch_keys, f"{name}.reg1: channel key mismatch")
    check(set(d["reg2"].keys()) == expected_ch_keys, f"{name}.reg2: channel key mismatch")
    check(set(d["reg3"].keys()) == expected_ch_keys, f"{name}.reg3: channel key mismatch")
    a_frac = [parse_q(p, f"{name}.a_frac[{i}]") for i, p in enumerate(d["a_frac"])]
    g_u_json = [parse_q(p, f"{name}.g_u[{i}]") for i, p in enumerate(d["g_u"])]
    zeta = parse_q(d["zeta_exact"], f"{name}.zeta_exact")
    w0_json = parse_q(d["w0_exact"], f"{name}.w0_exact")

    # 1. Reconstruct g(u) = (1 - u)^4 * sum a_k u^k and verify moments/BCs
    g_u = poly1_mul(poly1_pow([Fraction(1), Fraction(-1)], 4), [Fraction(0)] + a_frac)
    check(g_u == g_u_json, f"{name}: g_u mismatch vs a_frac")
    check(g_u[0] == 0 and g_u[1] == Fraction(2) * zeta, f"{name}: g(0)=0, g'(0)=2*zeta failed")
    I0 = poly1_moment(g_u, 0)
    check(I0 == 1, f"{name}: I0 != 1")
    if kill_u2:
        check(poly1_moment(g_u, 2) == 0, f"{name}: kill_u2 moment != 0")

    # 2. Independently verify Region I across all channels and all J < J0
    int_abs_g = int_abs_poly_u_pow(g_u, 0)
    rem_H = Fraction(math.comb(M_H + p_H - 1, p_H - 1)) * (Fraction(1, 20) ** M_H) / (Fraction(19, 20) ** p_H)
    n_ints = 0
    for h_ch in h_list:
        beta = 2 * h_ch
        ch_key = f"beta{beta}"
        Js = list(range(0, J0, 2)) if h_ch == 0 else list(range(h_ch, J0, 1))
        check(set(d["reg1"][ch_key].keys()) == {str(J) for J in Js}, f"{name}.{ch_key}: spin set mismatch")
        Y_ub = Fraction(10, 9) ** h_ch
        eps_rem = rem_H * Y_ub * int_abs_g
        for J in Js:
            Y_z = exact_jacobi_z_coeffs(J, beta)
            deg_x = len(Y_z) - 1 + (M_H - 1)
            P_x = [Fraction(0)] * (deg_x + 1)
            for k, yk in enumerate(Y_z):
                for m in range(M_H):
                    cm = Fraction(math.comb(m + p_H - 1, p_H - 1), 2 ** m)
                    P_x[k + m] += yk * cm * poly1_moment(g_u, 2 * (k + m))
            P_x[0] -= eps_rem
            verify_1d_intervals(P_x, d["reg1"][ch_key][str(J)], Fraction(0), x_max, f"{name}.reg1.{ch_key}.J{J}")
            n_ints += len(d["reg1"][ch_key][str(J)])

    # 3. Independently verify Region II (exact Sturm-Liouville double-IBP + AnalyticCore4D/EM4D constants)
    CONSTS = {
        0: (Fraction(41, 50), Fraction(7, 4), 1),
        4: (Fraction(8, 5), Fraction(4, 3), 25),
        8: (Fraction(87, 50), Fraction(4, 3), 81),
    }
    s_max = Fraction(1, (2 * J0 + 1) ** 2)
    for h_ch in h_list:
        beta = 2 * h_ch
        ch_key = f"beta{beta}"
        r2 = d["reg2"][ch_key]
        w0, N2_num, p2 = exact_frs_ibp(g_u, p_H, beta)
        check(w0 == w0_json and w0 > 0, f"{name}.{ch_key}: w0 mismatch")
        max_slice = Fraction(0)
        for ix in range(4):
            xa, xb = x_max * Fraction(ix, 4), x_max * Fraction(ix + 1, 4)
            ss = Fraction(0)
            for j in range(32):
                y0, y1 = Fraction(j, 32), Fraction(j + 1, 32)
                u0, u1 = y0 * y0, y1 * y1
                M_ij = poly2_bernstein_max_abs(N2_num, u0, u1, xa, xb)
                one_m_z = Fraction(1) - xb * u1 * u1
                H_lo = Fraction(1) - Fraction(1, 2) * xb * u1 * u1
                q_lo = Fraction(math.isqrt(math.isqrt((one_m_z.numerator * (1000 ** 4)) // one_m_z.denominator)), 1000)
                check(q_lo > 0 and q_lo ** 4 <= one_m_z, "q_lo invalid")
                den_lo = (H_lo ** p2) * (one_m_z ** (beta // 2)) * q_lo
                ss += Fraction(2, 32) * M_ij / den_lo
            if ss / w0 > max_slice:
                max_slice = ss / w0
        sqrt_C_half, K_rem1, beta_sq_shift = CONSTS[beta]
        fac_lam = Fraction(1) - Fraction(beta_sq_shift, (2 * J0 + 1) ** 2)
        check(fac_lam > 0, f"{name}.{ch_key}: fac_lam <= 0")
        tot_c = sqrt_C_half * (K_rem1 + max_slice) / fac_lam
        check(require_int(r2["beta"], f"{name}.{ch_key}.reg2.beta", min_val=0) == beta, f"{name}.{ch_key}: reg2 beta mismatch")
        stored_max_slice = parse_q(r2["max_slice"], f"{name}.{ch_key}.reg2.max_slice")
        check(stored_max_slice >= max_slice and stored_max_slice == max_slice, f"{name}.{ch_key}: reg2 max_slice mismatch")
        b0 = require_int(r2["b0"], f"{name}.{ch_key}.reg2.b0", min_val=1)
        stored_tot_c = parse_q(r2["tot_c"], f"{name}.{ch_key}.tot_c")
        check(stored_tot_c >= tot_c, f"{name}.{ch_key}: tot_c understated")
        b0_32_lo = Fraction(math.isqrt((b0 ** 3) * (1000 ** 2)), 1000)
        check(b0_32_lo * b0_32_lo <= Fraction(b0 ** 3), "b0_32_lo not lower bound")
        delta_II = Fraction(1) - stored_tot_c / b0_32_lo
        check(delta_II >= Fraction(1, 20), f"{name}.{ch_key}: delta_II < 1/20")
        stored_delta_II = parse_q(r2["delta_II"], f"{name}.{ch_key}.reg2.delta_II")
        check(stored_delta_II == delta_II, f"{name}.{ch_key}: reg2 delta_II mismatch vs recomputed {delta_II}")
        stored_c_II = parse_q(r2["c_II"], f"{name}.{ch_key}.reg2.c_II")
        check(stored_c_II > 0 and stored_c_II <= w0 * delta_II and stored_c_II == w0 * delta_II, f"{name}.{ch_key}: reg2 c_II mismatch/overstated vs certified floor w0*delta_II={w0 * delta_II}")

        # 4. Independently verify Region III
        r3 = d["reg3"][ch_key]
        check(require_int(r3["b0"], f"{name}.{ch_key}.reg3.b0", min_val=1) == b0, f"{name}.{ch_key}: reg3 b0 mismatch")
        K_tr = require_int(r3["K_tr"], f"{name}.{ch_key}.reg3.K_tr", min_val=1)
        M_H3 = require_int(r3["M_H3"], f"{name}.{ch_key}.reg3.M_H3", min_val=1)
        X_max_r3 = Fraction(b0 * b0)
        check(b0 * b0 < 4 * (K_tr + 1) ** 2, f"{name}.{ch_key}: Leibniz ratio >= 1")
        check(J0 >= K_tr + h_ch, f"{name}.{ch_key}: J0 < K_tr + h")
        x_r3_ub = min(x_max, X_max_r3 * s_max)
        M_tail = int_abs_poly_u_pow(g_u, 2 * K_tr) / ((Fraction(1) - x_r3_ub / 2) ** p_H)
        eps_Leib = M_tail * ((X_max_r3 / Fraction(4)) ** K_tr / Fraction(math.factorial(K_tr) ** 2))
        rem_H3 = Fraction(math.comb(M_H3 + p_H - 1, p_H - 1)) * ((x_r3_ub / 2) ** M_H3) / ((Fraction(1) - x_r3_ub / 2) ** p_H)
        Y_ub_r3 = (Fraction(1) / (Fraction(1) - x_r3_ub)) ** h_ch
        eps_H3 = rem_H3 * Y_ub_r3 * int_abs_g
        eps_III = eps_Leib + eps_H3
        check(parse_q(r3["eps_III"]) >= eps_III, f"{name}.{ch_key}: eps_III understated")
        eps_III_used = parse_q(r3["eps_III"])

        max_deg = K_tr - 1 + M_H3 - 1
        mat = [[Fraction(0)] * (max_deg + 1) for _ in range(max_deg + 1)]
        mat[0][0] -= eps_III_used
        q_s = [Fraction(1)]
        fact_sq, pow4 = 1, 1
        for k in range(K_tr):
            if k > 0:
                c_j = (2 * (k - 1) + 1 + beta) ** 2
                q_s = poly1_mul(q_s, [Fraction(1), Fraction(-c_j)])
                fact_sq *= k * k
                pow4 *= 4
            pref = Fraction((-1) ** k, pow4 * fact_sq)
            for m in range(M_H3):
                cm = Fraction(math.comb(m + p_H - 1, p_H - 1), 2 ** m)
                mom = poly1_moment(g_u, 2 * (k + m))
                ckm = pref * cm * mom
                for j, qj in enumerate(q_s):
                    mat[k + m][j + m] += ckm * qj
        mat = poly2_trim(mat)
        verify_2d_boxes(mat, r3["boxes"], X_max_r3, s_max, f"{name}.reg3.{ch_key}")

    print(f"  [PASS] {name}: zeta={zeta} ({float(zeta):.6f}), E_IR=0, J0={J0}, RegI={n_ints} ints, RegII+III verified.")
    return d


# =====================================================================
# Verifier 2: 2512.13780 STU-Symmetric Stripped Scalar Certificate (G1)
# =====================================================================
def exact_P2m_stu_Q_poly(m):
    """Exact Q_m(t) = (1 + t/3)^m * P_{2m}(sqrt((1-t)/(1+t/3))) in O(m^3) pure-int arithmetic."""
    if m == 0:
        return [Fraction(1)]
    # Precompute integer polynomials (1 - t)^r and (3 + t)^k for 0 <= r, k <= m
    pow_om = [[1]]
    for _ in range(m):
        prev = pow_om[-1]
        nxt = [0] * (len(prev) + 1)
        for i, v in enumerate(prev):
            nxt[i] += v
            nxt[i + 1] -= v
        pow_om.append(nxt)
    pow_op3 = [[1]]
    for _ in range(m):
        prev = pow_op3[-1]
        nxt = [0] * (len(prev) + 1)
        for i, v in enumerate(prev):
            nxt[i] += 3 * v
            nxt[i + 1] += v
        pow_op3.append(nxt)
    # Q_m_int[d] = 2^{2m} * 3^m * coeff_{t^d}(Q_m)
    Q_int = [0] * (m + 1)
    for r in range(m + 1):
        sign = -1 if ((m - r) & 1) else 1
        coef = sign * (3 ** r) * math.comb(2 * m, m - r) * math.comb(2 * m + 2 * r, 2 * m)
        a = pow_om[r]
        b = pow_op3[m - r]
        for i, av in enumerate(a):
            cav = coef * av
            for j, bv in enumerate(b):
                Q_int[i + j] += cav * bv
    den = (1 << (2 * m)) * (3 ** m)
    out = [Fraction(c, den) for c in Q_int]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def exact_stu_W1(g_u):
    A = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)], [Fraction(0), Fraction(-1)]]
    B = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)], [Fraction(0), Fraction(1, 3)]]
    two_p_xu2 = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(0)], [Fraction(0), Fraction(1)]]
    u_2d = [[Fraction(0)], [Fraction(1)]]
    x_2d = [[Fraction(0), Fraction(1)]]
    W = poly2_mul(two_p_xu2, [[c] for c in g_u])
    f = poly2_div_u(poly2_mul(poly2_mul(B, B), W))
    inner = poly2_add(
        poly2_mul(poly2_mul(u_2d, A), poly2_diff_u(f)),
        poly2_scale(Fraction(-4, 3), poly2_mul(poly2_mul(u_2d, x_2d), poly2_mul(B, W))),
    )
    W1 = poly2_scale(Fraction(-1), poly2_diff_u(inner))
    check(len(W1[0]) == 1 or all(v == 0 for v in W1[0][1:]), "W1_stu(0, x) depends on x")
    return W1, W1[0][0]


def preshift_poly2_in_x(W, x_mid_f):
    W_sh = poly2_shift_scale(W, Fraction(0), Fraction(1), x_mid_f, x_mid_f + Fraction(1))
    nu, nx = len(W_sh), len(W_sh[0])
    return [[IV(W_sh[i][k]) for i in range(nu)] for k in range(nx)]


def eval_preshifted_poly2_jet(cols_x, dx_iv, u_jet):
    u_mid = IV((u_jet.v0.lo + u_jet.v0.hi) // 2, (u_jet.v0.lo + u_jet.v0.hi) // 2, _raw=True)
    du = u_jet.v0 - u_mid
    f0 = IV(0); f1 = IV(0); f2 = IV(0)
    dxp = IV(1)
    for col in cols_x:
        d = len(col) - 1
        b = list(col)
        for i in range(d):
            for j in range(d - 1, i - 1, -1):
                b[j] = b[j] + b[j + 1] * u_mid
        g0 = b[d]
        for k in range(d - 1, -1, -1):
            g0 = g0 * du + b[k]
        g1 = IV(d) * b[d] if d >= 1 else IV(0)
        for k in range(d - 1, 0, -1):
            g1 = g1 * du + IV(k) * b[k]
        g2 = IV(d * (d - 1)) * b[d] if d >= 2 else IV(0)
        for k in range(d - 1, 1, -1):
            g2 = g2 * du + IV(k * (k - 1)) * b[k]
        f0 = f0 + g0 * dxp
        f1 = f1 + g1 * dxp
        f2 = f2 + g2 * dxp
        dxp = dxp * dx_iv
    return Jet2(f0, f1 * u_jet.v1, f2 * u_jet.v1 * u_jet.v1 + f1 * u_jet.v2)


def compute_exact_stu_reg2_bounds(W1_mat, w0, n_tau, n_v):
    require_int(n_tau, "compute_exact_stu_reg2_bounds.n_tau", min_val=1)
    require_int(n_v, "compute_exact_stu_reg2_bounds.n_v", min_val=1)
    C_bdry1_max = Fraction(0)
    C_bdry2_max = Fraction(0)
    C_bulk_max = Fraction(0)
    U1_mat = poly2_div_u(poly2_add(W1_mat, [[-w0]]))
    for itau in range(n_tau):
        t_lo_f, t_hi_f = Fraction(itau, 2 * n_tau), Fraction(itau + 1, 2 * n_tau)
        t_iv = IV(t_lo_f, t_hi_f)
        omt = IV(1) - t_iv
        q_tau = IV(1) - t_iv + t_iv * t_iv
        x_iv = IV(3) * t_iv * omt / q_tau
        alpha_iv = iv_sqrt(omt / q_tau)
        t_over_omt = t_iv / omt
        x_mid_f = Fraction((x_iv.lo + x_iv.hi) // 2, IV_SCALE)
        dx_iv = x_iv - IV(x_mid_f)
        W1_cols = preshift_poly2_in_x(W1_mat, x_mid_f)
        U1_cols = preshift_poly2_in_x(U1_mat, x_mid_f)

        z1_iv = IV(1) - IV(2) * t_iv
        dudv1_iv = z1_iv / (omt * q_tau)
        v1_j = Jet2(IV(1), IV(1), IV(0))
        y1_j = Jet2(t_iv) * v1_j * v1_j
        z1_j = Jet2(IV(1)) - Jet2(IV(2)) * y1_j
        om_v2_1 = Jet2(IV(1)) - v1_j * v1_j
        denom1_j = Jet2(IV(1)) - y1_j + y1_j * y1_j
        r1_j = (Jet2(IV(1)) + Jet2(t_over_omt) * om_v2_1) * Jet2(q_tau) / denom1_j
        sr1_j = jet2_sqrt(r1_j)
        dudv1_j = Jet2(q_tau / omt) * z1_j / (denom1_j * denom1_j * sr1_j)
        u1_j = Jet2(IV(1), dudv1_iv, dudv1_j.v1)
        W1_at1_j = eval_preshifted_poly2_jet(W1_cols, dx_iv, u1_j)
        W1t_at1_j = Jet2(alpha_iv) * W1_at1_j * Jet2(dudv1_iv, dudv1_j.v1, dudv1_j.v2)
        R1t_at1_j = W1t_at1_j - Jet2(IV(w0)) * om_v2_1 * om_v2_1
        omt_hi_14 = Fraction(iv_sqrt(iv_sqrt(IV(Fraction(1) - t_lo_f))).hi, IV_SCALE)
        b1_ub = R1t_at1_j.v0.abs_max() * omt_hi_14 / w0
        if b1_ub > C_bdry1_max:
            C_bdry1_max = b1_ub
        B2_iv = omt * (R1t_at1_j.v1 - R1t_at1_j.v0)
        b2_ub = B2_iv.abs_max() / (iv_fourth_root_lo(Fraction(1) - t_hi_f) * w0)
        if b2_ub > C_bdry2_max:
            C_bdry2_max = b2_ub

        ss = Fraction(0)
        for j in range(n_v):
            s0, s1 = Fraction(j, n_v), Fraction(j + 1, n_v)
            v_iv = IV(s0 * s0, s1 * s1)
            vj = Jet2(v_iv, IV(1), IV(0))
            v2j = vj * vj
            om_v2j = Jet2(IV(1)) - v2j
            yj = Jet2(t_iv) * v2j
            zj = Jet2(IV(1)) - Jet2(IV(2)) * yj
            om_yj = Jet2(IV(1)) - yj
            denj = Jet2(IV(1)) - yj + yj * yj
            rj = (Jet2(IV(1)) + Jet2(t_over_omt) * om_v2j) * Jet2(q_tau) / denj
            srj = jet2_sqrt(rj)
            uj = vj * srj
            dudvj = Jet2(q_tau / omt) * zj / (denj * denj * srj)
            U1_j = eval_preshifted_poly2_jet(U1_cols, dx_iv, uj)
            pieceB = Jet2(alpha_iv) * srj * U1_j * dudvj
            poly_y = Jet2(IV(-5)) + yj * (Jet2(IV(13)) + yj * (Jet2(IV(-13)) + yj * (Jet2(IV(9)) + yj * (Jet2(IV(-4)) + yj))))
            num_A = Jet2(t_iv * t_iv) * vj * v2j * poly_y
            sD_j = jet2_sqrt(om_yj * denj * denj * denj)
            pieceA = Jet2(IV(w0)) * (num_A / (sD_j * (zj + sD_j)) + Jet2(IV(2)) * vj - vj * v2j)
            Q1_j = pieceA + pieceB
            v2_iv = v_iv * v_iv
            W2_iv = -(IV(1) - IV(3) * t_iv * v2_iv) * Q1_j.v1 - v_iv * (IV(1) - t_iv * v2_iv) * Q1_j.v2
            dlead_iv = IV(w0) * (IV(2) - (IV(9) + IV(6) * t_iv) * v2_iv + IV(15) * t_iv * v2_iv * v2_iv)
            M_ij = (W2_iv + dlead_iv).abs_max()
            den_lo = iv_fourth_root_lo(Fraction(1) - t_hi_f * (s1 ** 4))
            ss += Fraction(2, n_v) * M_ij / den_lo
        if ss / w0 > C_bulk_max:
            C_bulk_max = ss / w0
    return C_bdry1_max, C_bdry2_max, C_bulk_max


def build_Wtilde_taylor_and_err(g_u, y_max, R):
    def binom_frac(alpha, k):
        res = Fraction(1)
        for j in range(k):
            res *= (alpha - j) / Fraction(j + 1)
        return res

    c_polys = [[Fraction(0)] for _ in range(R)]
    for n, gn in enumerate(g_u):
        if gn == 0:
            continue
        a_p = [binom_frac(Fraction(n + 1, 2), p) * ((-1) ** p) for p in range(R)]
        b_q = [binom_frac(Fraction(-(n + 5), 2), q) * ((-1) ** q) for q in range(R)]
        for p in range(R):
            for q in range(R - p):
                r = p + q
                coef = gn * a_p[p] * b_q[q]
                d1 = n + 2 * q
                if len(c_polys[r]) <= d1:
                    c_polys[r].extend([Fraction(0)] * (d1 + 1 - len(c_polys[r])))
                c_polys[r][d1] += Fraction(2) * coef
                if r + 1 < R:
                    d2 = n + 2 * q + 2
                    if len(c_polys[r + 1]) <= d2:
                        c_polys[r + 1].extend([Fraction(0)] * (d2 + 1 - len(c_polys[r + 1])))
                    c_polys[r + 1][d2] += coef

    max_n = len(g_u) - 1
    check(R >= (max_n + 3) // 2 + 1, f"R={R} too small for max_n={max_n}")
    eps_W = Fraction(0)
    for n, gn in enumerate(g_u):
        if gn == 0:
            continue
        a_p = [binom_frac(Fraction(n + 1, 2), p) * ((-1) ** p) for p in range(R + 1)]
        b_q = [binom_frac(Fraction(-(n + 5), 2), q) * ((-1) ** q) for q in range(R + 1)]
        rho_b = (Fraction(n + 5, 2) + R) / Fraction(R + 1)
        check(y_max < 1 and rho_b * y_max < 1, "y_max too large for geometric tail")
        Ra_ub = abs(a_p[R]) * (y_max ** R) / (Fraction(1) - y_max)
        Rb_ub = b_q[R] * (y_max ** R) / (Fraction(1) - rho_b * y_max)
        Ta_ub = sum(abs(a_p[p]) * (y_max ** p) for p in range(R))
        Tb_ub = sum(b_q[q] * (y_max ** q) for q in range(R))
        err_n = Fraction(0)
        for p in range(R):
            for q in range(R):
                if p + q >= R:
                    err_n += abs(a_p[p]) * b_q[q] * (y_max ** (p + q)) * (Fraction(2, n + 2 * q + 1) + y_max * Fraction(1, n + 2 * q + 3))
                elif p + q == R - 1:
                    err_n += abs(a_p[p]) * b_q[q] * (y_max ** R) * Fraction(1, n + 2 * q + 3)
        err_n += (Ra_ub * Tb_ub + Ta_ub * Rb_ub + Ra_ub * Rb_ub) * (Fraction(2, n + 1) + y_max * Fraction(1, n + 3))
        eps_W += abs(gn) * err_n
    return c_polys, eps_W


def _verify_stu_reg1_spin(args):
    m, l_II, b0, g_u, int_abs_W_max, sd, name = args
    l = 2 * m
    x_top = parse_q(sd["x_top"], f"{name}.reg1.l{l}.x_top")
    if l < l_II:
        check(x_top == Fraction(1), f"{name}.reg1.l{l}: expected x_top=1 for l < l_II")
    else:
        x_req = min(Fraction(1), Fraction(3 * b0 * b0, (2 * l + 1) ** 2))
        check(x_top >= x_req and x_top <= Fraction(1), f"{name}.reg1.l{l}: x_top={x_top} < x_req={x_req}")
    phi_tilde = [parse_q(p) for p in sd["phi_tilde"]]
    eps_m = parse_q(sd["eps_m"])
    check(eps_m >= 0 and eps_m <= Fraction(5, 10 ** 11), f"{name}.reg1.l{l}: eps_m={eps_m} out of [0, 5e-11]")
    Q_m = exact_P2m_stu_Q_poly(m)
    B_m = [Fraction(math.comb(m, k), 3 ** k) for k in range(m + 1)]
    R_pos = poly1_add(Q_m, [-v for v in poly1_mul(B_m, phi_tilde)])
    p_up = poly1_add([eps_m * v for v in B_m], R_pos)
    p_lo = poly1_add([eps_m * v for v in B_m], [-v for v in R_pos])
    verify_1d_intervals(p_up, sd["enclosure"]["up_intervals"], Fraction(0), x_top, f"{name}.reg1.l{l}.enc_up")
    verify_1d_intervals(p_lo, sd["enclosure"]["lo_intervals"], Fraction(0), x_top, f"{name}.reg1.l{l}.enc_lo")
    P_x = [Fraction(0)] * (len(phi_tilde) + 1)
    for r, cr in enumerate(phi_tilde):
        P_x[r] += cr * Fraction(2) * poly1_moment(g_u, 2 * r)
        P_x[r + 1] += cr * poly1_moment(g_u, 2 * r + 2)
    P_x[0] -= eps_m * int_abs_W_max
    while len(P_x) > 1 and P_x[-1] == 0:
        P_x.pop()
    verify_1d_intervals(P_x, sd["intervals"], Fraction(0), x_top, f"{name}.reg1.l{l}")
    return (len(sd["intervals"]), eps_m)


def verify_stu_cert(cert_path):
    name = os.path.basename(cert_path)
    d = load_json_strict(cert_path)
    check(require_int(d["E_IR"], f"{name}.E_IR") == 0, f"{name}: E_IR != 0")
    check(d["sector"] == "stripped_scalar_stu", f"{name}: unexpected sector={d['sector']!r}")
    check(d["paper"] == "arXiv:2512.13780", f"{name}: unexpected paper={d['paper']!r}")
    l_II = require_int(d["l_II"], f"{name}.l_II", min_val=2)
    l0 = require_int(d["l0"], f"{name}.l0", min_val=2)
    b0 = require_int(d["b0"], f"{name}.b0", min_val=20)
    check(l_II % 2 == 0, f"{name}: l_II={l_II} must be even")
    check(l0 % 2 == 0, f"{name}: l0={l0} must be even")
    check(l_II <= l0, f"{name}: l_II > l0")
    K_tr_top = require_int(d["K_tr"], f"{name}.K_tr", min_val=1)
    R_taylor_top = require_int(d["R_taylor"], f"{name}.R_taylor", min_val=1)
    a_frac = [parse_q(p, f"{name}.a_frac[{i}]") for i, p in enumerate(d["a_frac"])]
    g_u_json = [parse_q(p, f"{name}.g_u[{i}]") for i, p in enumerate(d["g_u"])]
    C_phi = parse_q(d["C_phi_exact"], f"{name}.C_phi_exact")
    w0_json = parse_q(d["w0_exact"], f"{name}.w0_exact")

    g_u = poly1_mul([Fraction(1), Fraction(-2), Fraction(1)], [Fraction(0)] + a_frac)
    check(g_u == g_u_json, f"{name}: g_u mismatch")
    check(g_u[0] == 0, f"{name}: g(0) != 0")
    check(poly1_moment(g_u, 0) == 1, f"{name}: I0 != 1")
    check(poly1_moment(g_u, 2) == 0, f"{name}: I2 != 0")
    check(C_phi == Fraction(3) * a_frac[0] and C_phi < Fraction(657, 10), f"{name}: C_phi >= 65.7 or mismatch")

    # Region I: verify EVERY spin's x_top coverage, Phi_m enclosure, AND P_x positivity (parallel stdlib workers!)
    int_abs_W_max = Fraction(2) * int_abs_poly_u_pow(g_u, 0) + int_abs_poly_u_pow(g_u, 2)
    check(set(d["reg1"].keys()) == {str(2 * m) for m in range(l0 // 2)}, f"{name}.reg1: spin set mismatch")
    tasks = [(m, l_II, b0, g_u, int_abs_W_max, d["reg1"][str(2 * m)], name) for m in range(l0 // 2)]
    with ProcessPoolExecutor(max_workers=24) as ex:
        reg1_res = list(ex.map(_verify_stu_reg1_spin, tasks))
    n_ints = sum(r[0] for r in reg1_res)
    max_eps_m = max(r[1] for r in reg1_res)

    # Region II: exact FixedIV interval verification (for ALL even l >= l_II!)
    check(b0 >= 20, f"{name}.reg2: b0={b0} < 20 required for sonin_polya_v1_const_lt_sq")
    W1_mat, w0 = exact_stu_W1(g_u)
    check(w0 == w0_json and w0 > 0, f"{name}: w0 mismatch")
    r2 = d["reg2"]
    b1, b2, bk = compute_exact_stu_reg2_bounds(W1_mat, w0, r2["n_tau"], r2["n_v"])
    fac_lam = Fraction(1) - Fraction(1, (2 * l_II + 1) ** 2)
    C_half = Fraction(41, 50) * b1 / fac_lam
    C_32 = Fraction(41, 50) * (Fraction(7, 4) + (b2 + bk) / fac_lam)
    check(parse_q(r2["C_half"]) >= C_half, f"{name}.reg2: C_half understated")
    check(parse_q(r2["C_32"]) >= C_32, f"{name}.reg2: C_32 understated")
    check(parse_q(r2["C_bdry1_raw"], f"{name}.reg2.C_bdry1_raw") == b1, f"{name}.reg2: C_bdry1_raw mismatch")
    check(parse_q(r2["C_bdry2_raw"], f"{name}.reg2.C_bdry2_raw") == b2, f"{name}.reg2: C_bdry2_raw mismatch")
    check(parse_q(r2["C_bulk_raw"], f"{name}.reg2.C_bulk_raw") == bk, f"{name}.reg2: C_bulk_raw mismatch")
    sb0_lo = Fraction(math.isqrt(b0 * (1000 ** 2)), 1000)
    b0_32_lo = Fraction(math.isqrt((b0 ** 3) * (1000 ** 2)), 1000)
    check(sb0_lo * sb0_lo <= b0 and b0_32_lo * b0_32_lo <= b0 ** 3, "sqrt/pow32 lower bound failed")
    delta_II = Fraction(1) - parse_q(r2["C_half"]) / sb0_lo - parse_q(r2["C_32"]) / b0_32_lo
    check(delta_II >= Fraction(1, 20), f"{name}.reg2: delta_II < 1/20")
    check(parse_q(r2["delta_II"], f"{name}.reg2.delta_II") == delta_II, f"{name}.reg2: delta_II mismatch vs recomputed {delta_II}")
    c_II = parse_q(r2["c_II"], f"{name}.reg2.c_II")
    check(c_II > 0 and c_II <= w0 * delta_II and c_II == w0 * delta_II, f"{name}.reg2: c_II={c_II} exceeds certified floor w0*delta_II={w0 * delta_II}")

    # Region III: exact multi-strip v-substituted 2D polynomial verification
    r3 = d["reg3"]
    check(require_int(r3["b0"], f"{name}.reg3.b0", min_val=20) == b0, f"{name}.reg3: b0 mismatch")
    X_max_r3 = Fraction(b0 * b0)
    s_max = Fraction(1, (2 * l0 + 1) ** 2)
    strips = r3["strips"]
    check(isinstance(strips, list) and len(strips) >= 1, f"{name}.reg3: empty strips")
    prev_strip_x = Fraction(0)
    concat_boxes = []
    max_strip_K = 0
    for si, st in enumerate(strips):
        x_lo_s = parse_q(st["x_lo"], f"{name}.reg3.strip{si}.x_lo")
        x_hi_s = parse_q(st["x_hi"], f"{name}.reg3.strip{si}.x_hi")
        check(x_lo_s == prev_strip_x and x_lo_s < x_hi_s, f"{name}.reg3.strip{si}: bad strip tiling [{x_lo_s}, {x_hi_s}] after {prev_strip_x}")
        K_s = require_int(st["K_tr"], f"{name}.reg3.strip{si}.K_tr", min_val=1)
        check(l0 // 2 >= K_s, f"{name}.reg3.strip{si}: l0//2={l0 // 2} < K_tr={K_s}")
        R_s = require_int(st["R_taylor"], f"{name}.reg3.strip{si}.R_taylor", min_val=1)
        check(R_s == R_taylor_top, f"{name}.reg3.strip{si}: R_taylor={R_s} != top-level {R_taylor_top}")
        if K_s > max_strip_K:
            max_strip_K = K_s
        y_max_s = x_hi_s * s_max
        check(x_hi_s < Fraction(4 * (K_s + 1) ** 2), f"{name}.reg3.strip{si}: Leibniz ratio >= 1")
        c_polys_s, eps_W_s = build_Wtilde_taylor_and_err(g_u, y_max_s, R_s)
        M_tail_s = sum(int_abs_poly_u_pow(c_polys_s[r], 2 * K_s) * (y_max_s ** r) for r in range(R_s))
        eps_Leib_s = M_tail_s * ((x_hi_s / Fraction(4)) ** K_s / Fraction(math.factorial(K_s) ** 2))
        eps_III_s = eps_W_s + eps_Leib_s
        check(parse_q(st["eps_III"]) >= eps_III_s, f"{name}.reg3.strip{si}: eps_III understated")
        eps_III_used = parse_q(st["eps_III"])

        max_deg_s = (K_s - 1) + (R_s - 1)
        mat_s = [[Fraction(0)] * (max_deg_s + 1) for _ in range(max_deg_s + 1)]
        mat_s[0][0] -= eps_III_used
        q_s = [Fraction(1)]
        fact_sq, pow4 = 1, 1
        for k in range(K_s):
            if k > 0:
                c_j = (4 * (k - 1) + 1) ** 2
                q_s = poly1_mul(q_s, [Fraction(1), Fraction(-c_j)])
                fact_sq *= k * k
                pow4 *= 4
            pref = Fraction((-1) ** k, pow4 * fact_sq)
            for r in range(R_s):
                m_rk = poly1_moment(c_polys_s[r], 2 * k)
                if m_rk == 0:
                    continue
                for j, qj in enumerate(q_s):
                    mat_s[k + r][j + r] += pref * m_rk * qj
        mat_s = poly2_trim(mat_s)
        verify_2d_boxes(mat_s, st["boxes"], x_hi_s, s_max, f"{name}.reg3.strip{si}", X_min=x_lo_s)
        concat_boxes.extend(st["boxes"])
        prev_strip_x = x_hi_s
    check(prev_strip_x == X_max_r3, f"{name}.reg3: strips end at {prev_strip_x} != {X_max_r3}")
    check(max_strip_K == K_tr_top, f"{name}.reg3: max strip K_tr={max_strip_K} != top-level {K_tr_top}")
    check(r3["boxes"] == concat_boxes, f"{name}.reg3: flat boxes list does not match concatenated strip boxes")
    print(f"  [PASS] {name}: C_phi={C_phi} ({float(C_phi):.6f} < 65.7), E_IR=0, l0={l0}, b0={b0}, RegI={n_ints} ints (max_eps_m={float(max_eps_m):.4e}), RegII+III ({len(strips)} strips, {len(concat_boxes)} boxes) verified.")
    return d


# =====================================================================
# Verifier 3: Strict Literal-Def JSON <-> Lean Sync Audit
# =====================================================================
def strip_lean_comments_and_strings(src):
    # Remove nested /- ... -/ block comments, -- line comments, "..." strings, and '...' char literals
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        elif depth == 0 and src[i] == '"':
            in_str = True
            out.append('""')
            i += 1
        elif depth == 0 and src[i] == "'":
            # Lean char literal ('a', '\n', '\"', '\\', etc.) — distinguish from prime in ident (e.g. h')
            if i + 2 < n and src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'":
                out.append("''")
                i += 4
            elif i + 2 < n and src[i + 1] != "'" and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append("''")
                i += 3
            else:
                out.append(src[i])
                i += 1
        elif depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


_TOP_DECL_RE = re.compile(
    r"(?m)^(?:def|theorem|lemma|structure|inductive|class|instance|private|protected|namespace|end|import|open|section|variable|abbrev|noncomputable|set_option|#eval|#check|#print)\b"
)


def _extract_def_rhs(code, name, type_regex):
    """Extract the FULL RHS of a unique top-level `def <name> : <type> := <rhs>` up to the next top-level decl."""
    any_re = re.compile(rf"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*def\s+{re.escape(name)}\b")
    any_matches = list(any_re.finditer(code))
    check(len(any_matches) == 1, f"Sync FAIL: expected unique def {name} (at any indentation), found {len(any_matches)}")
    hdr_re = re.compile(rf"(?m)^def\s+{re.escape(name)}\s*:\s*{type_regex}\s*:=")
    matches = list(hdr_re.finditer(code))
    check(len(matches) == 1, f"Sync FAIL: expected column-0 def {name} with type {type_regex}, found {len(matches)}")
    start = matches[0].end()
    nxt = _TOP_DECL_RE.search(code, start)
    end = nxt.start() if nxt is not None else len(code)
    return code[start:end].strip()


class _LeanLiteralParser:
    """Strictly-consuming recursive-descent parser for Lean literal ASTs (ZERO unconsumed tokens allowed)."""

    def __init__(self, text, label):
        self.s = text
        self.n = len(text)
        self.i = 0
        self.label = label

    def _ws(self):
        while self.i < self.n and self.s[self.i].isspace():
            self.i += 1

    def expect_eof(self):
        self._ws()
        check(self.i == self.n, f"Sync FAIL ({self.label}): unexpected trailing tokens {self.s[self.i : self.i + 40]!r}")

    def expect_char(self, ch):
        self._ws()
        check(self.i < self.n and self.s[self.i] == ch, f"Sync FAIL ({self.label}): expected {ch!r} at {self.s[self.i : self.i + 24]!r}")
        self.i += 1

    def peek_char(self):
        self._ws()
        return self.s[self.i] if self.i < self.n else ""

    def parse_nat(self):
        self._ws()
        m = re.match(r"\d+", self.s[self.i :])
        check(m is not None, f"Sync FAIL ({self.label}): expected Nat literal at {self.s[self.i : self.i + 24]!r}")
        self.i += m.end()
        return int(m.group(0))

    def parse_int(self):
        self._ws()
        m = re.match(r"-?\d+", self.s[self.i :])
        check(m is not None, f"Sync FAIL ({self.label}): expected Int literal at {self.s[self.i : self.i + 24]!r}")
        self.i += m.end()
        return int(m.group(0))

    def parse_ident(self):
        self._ws()
        m = re.match(r"[A-Za-z_][A-Za-z0-9_]*", self.s[self.i :])
        check(m is not None, f"Sync FAIL ({self.label}): expected identifier at {self.s[self.i : self.i + 24]!r}")
        self.i += m.end()
        return m.group(0)

    def parse_q(self):
        self.expect_char("⟨")
        num = self.parse_int()
        self.expect_char(",")
        den = self.parse_nat()
        self.expect_char("⟩")
        check(den > 0, f"Sync FAIL ({self.label}): non-positive denominator {den}")
        return Fraction(num, den)

    def parse_list(self, elem_fn):
        self.expect_char("[")
        out = []
        if self.peek_char() == "]":
            self.i += 1
            return out
        while True:
            out.append(elem_fn())
            nxt = self.peek_char()
            if nxt == ",":
                self.i += 1
            elif nxt == "]":
                self.i += 1
                return out
            else:
                raise VerificationError(f"Sync FAIL ({self.label}): expected ',' or ']' at {self.s[self.i : self.i + 32]!r}")

    def parse_int_cert(self):
        self.expect_char("⟨")
        a = self.parse_q()
        self.expect_char(",")
        b = self.parse_q()
        self.expect_char(",")
        extra = self.parse_nat()
        self.expect_char(",")
        poly = self.parse_list(self.parse_int)
        self.expect_char("⟩")
        return (a, b, extra, poly)

    def parse_frs_spin_entry(self):
        self.expect_char("(")
        spin = self.parse_nat()
        self.expect_char(",")
        certs = self.parse_list(self.parse_int_cert)
        self.expect_char(")")
        return (spin, certs)

    def parse_stu_spin_entry(self):
        self.expect_char("(")
        spin = self.parse_nat()
        self.expect_char(",")
        x_top = self.parse_q()
        self.expect_char(",")
        certs = self.parse_list(self.parse_int_cert)
        self.expect_char(")")
        return (spin, x_top, certs)

    def parse_reg3_box(self):
        self.expect_char("⟨")
        x0 = self.parse_q()
        self.expect_char(",")
        x1 = self.parse_q()
        self.expect_char(",")
        s0 = self.parse_q()
        self.expect_char(",")
        s1 = self.parse_q()
        self.expect_char(",")
        dy = self.parse_nat()
        self.expect_char(",")
        mat_name = self.parse_ident()
        self.expect_char("⟩")
        return (x0, x1, s0, s1, dy, mat_name)


def _parse_lean_nat_def(code, name):
    rhs = _extract_def_rhs(code, name, r"Nat")
    p = _LeanLiteralParser(rhs, name)
    val = p.parse_nat()
    p.expect_eof()
    return val


def _parse_lean_q_def(code, name):
    rhs = _extract_def_rhs(code, name, r"Q")
    p = _LeanLiteralParser(rhs, name)
    val = p.parse_q()
    p.expect_eof()
    return val


def _parse_lean_q_list_def(code, name):
    rhs = _extract_def_rhs(code, name, r"List\s+Q")
    p = _LeanLiteralParser(rhs, name)
    val = p.parse_list(p.parse_q)
    p.expect_eof()
    return val


def _parse_lean_int_list_def(code, name):
    rhs = _extract_def_rhs(code, name, r"List\s+Int")
    p = _LeanLiteralParser(rhs, name)
    val = p.parse_list(p.parse_int)
    p.expect_eof()
    return val


def _extract_lean_poly2_matrix(code, bname):
    rhs = _extract_def_rhs(code, bname, r"List\s+Poly1")
    p = _LeanLiteralParser(rhs, bname)
    rows = p.parse_list(lambda: p.parse_list(p.parse_int))
    p.expect_eof()
    check(len(rows) >= 1, f"Sync FAIL: empty Region III matrix {bname}")
    return rows


def _extract_lean_reg3_boxes(code, list_name):
    rhs = _extract_def_rhs(code, list_name, r"List\s+Reg3BoxCert")
    p = _LeanLiteralParser(rhs, list_name)
    boxes = p.parse_list(p.parse_reg3_box)
    p.expect_eof()
    check(len(boxes) >= 1, f"Sync FAIL: empty Reg3BoxCert list {list_name}")
    return boxes


def _extract_structure_body(code, struct_name):
    any_re = re.compile(rf"(?m)^\s*(?:(?:private|protected)\s+)*structure\s+{re.escape(struct_name)}\b")
    any_matches = list(any_re.finditer(code))
    check(len(any_matches) == 1, f"Sync FAIL: expected unique structure {struct_name}, found {len(any_matches)}")
    hdr_re = re.compile(rf"(?m)^structure\s+{re.escape(struct_name)}\b")
    matches = list(hdr_re.finditer(code))
    check(len(matches) == 1, f"Sync FAIL: expected column-0 structure {struct_name}, found {len(matches)}")
    start = matches[0].end()
    nxt = _TOP_DECL_RE.search(code, start)
    end = nxt.start() if nxt is not None else len(code)
    return code[start:end]


def _extract_theorem_body(code, thm_name):
    any_re = re.compile(rf"(?m)^\s*(?:(?:private|protected)\s+)*theorem\s+{re.escape(thm_name)}\b")
    any_matches = list(any_re.finditer(code))
    check(len(any_matches) == 1, f"Sync FAIL: expected unique theorem {thm_name} (at any indentation), found {len(any_matches)}")
    hdr_re = re.compile(rf"(?m)^theorem\s+{re.escape(thm_name)}\s*(?=\{{|\(|:)")
    matches = list(hdr_re.finditer(code))
    check(len(matches) == 1, f"Sync FAIL: expected column-0 theorem {thm_name}, found {len(matches)}")
    start = matches[0].end()
    nxt = _TOP_DECL_RE.search(code, start)
    end = nxt.start() if nxt is not None else len(code)
    return code[start:end]


def _parse_lean_frs_reg1_channel(code, prefix, ch_name):
    """Strictly parse ALL Region I batches referenced by `{prefix}_reg1_{ch_name}_all_ok`."""
    all_ok_body = _extract_theorem_body(code, f"{prefix}_reg1_{ch_name}_all_ok")
    batch_re = re.compile(rf"\b({re.escape(prefix)}Reg1_{re.escape(ch_name)}_b\d+)\.all\b")
    batches = batch_re.findall(all_ok_body)
    check(len(batches) >= 1 and len(set(batches)) == len(batches), f"Sync FAIL: invalid Region I batch list in {prefix}_reg1_{ch_name}_all_ok")
    # Also confirm every batch appears in the spin-coverage theorem
    cov_body = _extract_theorem_body(code, f"{prefix}_reg1_spin_coverage")
    for bname in batches:
        check(re.search(rf"\b{re.escape(bname)}\b", cov_body) is not None, f"Sync FAIL: {bname} missing from {prefix}_reg1_spin_coverage")
    parsed_spins = {}
    for bname in batches:
        rhs = _extract_def_rhs(code, bname, rf"List\s*\(\s*Nat\s*×\s*List\s+{re.escape(prefix)}IntCert\s*\)")
        p = _LeanLiteralParser(rhs, bname)
        entries = p.parse_list(p.parse_frs_spin_entry)
        p.expect_eof()
        for spin, certs in entries:
            check(spin not in parsed_spins, f"Sync FAIL: duplicate spin {spin} in {bname}")
            parsed_spins[spin] = certs
    return parsed_spins


def _parse_lean_stu_reg1_all(code):
    """Strictly parse ALL 73 STU Region I batches referenced by `scSTU_reg1_all_ok` and `scSTU_reg1_spin_coverage`."""
    all_ok_body = _extract_theorem_body(code, "scSTU_reg1_all_ok")
    batches = re.findall(r"\b(scSTUReg1_s\d+_b\d+)\.all\b", all_ok_body)
    check(len(batches) == 73 and len(set(batches)) == 73, f"Sync FAIL: expected 73 unique STU RegI batches in scSTU_reg1_all_ok, got {len(batches)}")
    cov_body = _extract_theorem_body(code, "scSTU_reg1_spin_coverage")
    for bname in batches:
        check(re.search(rf"\b{re.escape(bname)}\b", cov_body) is not None, f"Sync FAIL: {bname} missing from scSTU_reg1_spin_coverage")
    parsed_spins = {}
    for bname in batches:
        rhs = _extract_def_rhs(code, bname, r"List\s*\(\s*Nat\s*×\s*Q\s*×\s*List\s+scSTUIntCert\s*\)")
        p = _LeanLiteralParser(rhs, bname)
        entries = p.parse_list(p.parse_stu_spin_entry)
        p.expect_eof()
        for spin, x_top, certs in entries:
            check(spin not in parsed_spins, f"Sync FAIL: duplicate STU spin {spin} in {bname}")
            parsed_spins[spin] = (x_top, certs)
    return parsed_spins


def verify_lean_sync(cert_map):
    # 1. Hygiene check across ALL .lean files in EftGrav4DStripped1Loop (including root module)
    root_lean = os.path.join(os.path.dirname(LEAN_DIR), "EftGrav4DStripped1Loop.lean")
    lean_files = sorted(f for f in os.listdir(LEAN_DIR) if f.endswith(".lean"))
    all_lean_paths = ([("EftGrav4DStripped1Loop.lean", root_lean)] if os.path.exists(root_lean) else []) + [
        (fn, os.path.join(LEAN_DIR, fn)) for fn in lean_files
    ]
    check(len(lean_files) == 27 and "AxiomAudit.lean" in lean_files, f"Expected 27 Lean package files (incl. AxiomAudit.lean), found {len(lean_files)}")
    for fn, fpath in all_lean_paths:
        raw = open(fpath, "r", encoding="utf-8").read()
        code = strip_lean_comments_and_strings(raw)
        check(not re.search(r"\bsorry\b", code), f"Lean hygiene FAIL: `sorry` in {fn}")
        check(not re.search(r"\bsorryAx\b", code), f"Lean hygiene FAIL: `sorryAx` in {fn}")
        check(not re.search(r"\badmit\b", code), f"Lean hygiene FAIL: `admit` in {fn}")
        check(not re.search(r"\bnative_decide\b", code), f"Lean hygiene FAIL: `native_decide` in {fn}")
        check(not re.search(r"\bdecide\s+\+native\b", code), f"Lean hygiene FAIL: `decide +native` in {fn}")
        check("debug.skipKernelTC" not in code, f"Lean hygiene FAIL: `debug.skipKernelTC` in {fn}")
        check(not re.search(r"\baxiom\s+", code), f"Lean hygiene FAIL: custom `axiom` in {fn}")
        if fn.startswith("Stripped"):
            check(not re.search(r"\b(E_IR|eIR|epsCut)\b", code), f"Lean hygiene FAIL: forbidden E_IR/epsCut identifier in {fn}")
            nss = re.findall(r"(?m)^\s*namespace\s+(\S+)", code)
            ends = re.findall(r"(?m)^\s*end\s+(\S+)", code)
            check(nss == ["EftGrav4DStripped1Loop"] and ends == ["EftGrav4DStripped1Loop"], f"Lean hygiene FAIL: unexpected/decoy namespace block in {fn}: {nss}/{ends}")
            check(not re.search(r"(?m)^[ \t]+(?:def|theorem|lemma|structure|namespace|end)\b", code), f"Lean hygiene FAIL: indented top-level declaration in {fn}")

    # 2. Complete strict literal-def sync bound to exact named `def` and `theorem` blocks
    mapping = [
        ("StrippedScalarFixedT.lean", "cert_stripped_scalar_fixedt.json", "frsSc", "frs", "StrippedScalarFixedTCompositionalInterface", "frsSc_exact_zero_eir_bound", "frsScZetaExact", "c2Term", "irLoopTerm"),
        ("StrippedPhoton1Loop.lean", "cert_stripped_photon_1loop.json", "frsPh", "frs", "StrippedPhoton1LoopCompositionalInterface", "frsPh_exact_zero_eir_bound", "frsPhZetaExact", "alpha2Term", "irLoopTerm"),
        ("StrippedGrav4h1Loop.lean", "cert_stripped_grav4h_1loop.json", "frsGr", "frs", "StrippedGrav4h1LoopCompositionalInterface", "frsGr_exact_zero_eir_bound", "frsGrZetaExact", "g4Term", "irLoopTerm"),
        ("StrippedScalarSTU.lean", "cert_stripped_scalar_stu.json", "scSTU", "stu", "StrippedScalarSTUCompositionalInterface", "swampland_stripped_scalar_stu_exact", "scSTUCPhiExact", "c20M4", "gravLoop"),
    ]
    checked_mods = 0
    total_r1_checked = 0
    total_r2_checked = 0
    total_r3_boxes_checked = 0
    total_r3_rows_checked = 0
    for lean_fn, cert_fn, prefix, kind, iface_name, headline_thm, bound_ident, w_field, l_field in mapping:
        lean_path = os.path.join(LEAN_DIR, lean_fn)
        if cert_fn not in cert_map:
            continue
        check(os.path.exists(lean_path), f"Missing Lean module {lean_fn} for {cert_fn}")
        d = cert_map[cert_fn]
        if kind == "stu":
            sub_fns = (
                ["StrippedScalarSTUBase.lean", "StrippedScalarSTUReg3.lean", lean_fn]
                + [f"StrippedScalarSTUReg1_{i}.lean" for i in range(15)]
            )
            parts = []
            for sub_fn in sub_fns:
                sub_p = os.path.join(LEAN_DIR, sub_fn)
                check(os.path.exists(sub_p), f"Missing STU Lean shard {sub_fn}")
                parts.append(strip_lean_comments_and_strings(open(sub_p, "r", encoding="utf-8").read()))
            code = "\n".join(parts)
        else:
            code = strip_lean_comments_and_strings(open(lean_path, "r", encoding="utf-8").read())

        g_exp = [parse_q(p, f"{cert_fn}.g_u[{i}]") for i, p in enumerate(d["g_u"])]
        check(_parse_lean_q_list_def(code, f"{prefix}GU") == g_exp, f"Sync FAIL: {prefix}GU mismatch in {lean_fn}")
        g_den = _parse_lean_nat_def(code, f"{prefix}GDen")
        check(g_den > 0, f"Sync FAIL: non-positive {prefix}GDen={g_den} in {lean_fn}")
        g_nums = _parse_lean_int_list_def(code, f"{prefix}GNums")
        check(len(g_nums) == len(g_exp) and [Fraction(v, g_den) for v in g_nums] == g_exp, f"Sync FAIL: {prefix}GNums/{prefix}GDen mismatch in {lean_fn}")
        mom_lcm = _parse_lean_nat_def(code, f"{prefix}MomLcm")
        check(mom_lcm > 0, f"Sync FAIL: non-positive {prefix}MomLcm={mom_lcm} in {lean_fn}")
        mom_orders = [0, 2] if kind == "stu" else [0]
        for m_ord in mom_orders:
            check(all(mom_lcm % (i + m_ord + 1) == 0 for i in range(len(g_nums))), f"Sync FAIL: {prefix}MomLcm={mom_lcm} not divisible for m={m_ord} in {lean_fn}")
        check(_parse_lean_q_def(code, f"{prefix}W0Exact") == parse_q(d["w0_exact"], f"{cert_fn}.w0_exact"), f"Sync FAIL: {prefix}W0Exact mismatch in {lean_fn}")
        # Strict whitespace-normalized exact structural check of CompositionalInterface & headline theorem
        # (rejects hardcoded literals, multiline expression injections like `(X.den +\n 1)`, extra fields, or altered proof terms)
        iface_norm = " ".join(_extract_structure_body(code, iface_name).split())
        thm_norm = " ".join(_extract_theorem_body(code, headline_thm).split())
        expected_iface = (
            f"(R : Type) [OCR : OrderedCommRing R] where "
            f"{w_field} : R {l_field} : R heavySum : R "
            f"heavy_nonneg : OCR.le OCR.zero heavySum "
            f"dispersion_ineq : OCR.le heavySum "
            f"(OCR.add (OCR.mul (ofNatR (R := R) {bound_ident}.den) {w_field}) "
            f"(OCR.mul (ofNatR (R := R) {bound_ident}.num.toNat) {l_field}))"
        )
        expected_thm = (
            f"[OCR : OrderedCommRing R] (I : {iface_name} R) : "
            f"OCR.le (OCR.neg (OCR.mul (ofNatR (R := R) {bound_ident}.num.toNat) I.{l_field})) "
            f"(OCR.mul (ofNatR (R := R) {bound_ident}.den) I.{w_field}) := "
            f"zero_eir_bound_of_dispersion I.heavy_nonneg I.dispersion_ineq"
        )
        expected_thm_full = f"{{R : Type}} {expected_thm}"
        check(
            iface_norm == expected_iface,
            f"Sync FAIL: {iface_name} structural mismatch (must derive numerals from {bound_ident} verbatim) in {lean_fn}",
        )
        check(
            thm_norm == expected_thm_full,
            f"Sync FAIL: {headline_thm} structural mismatch (must derive numerals from {bound_ident} verbatim) in {lean_fn}",
        )

        if kind == "frs":
            check(_parse_lean_q_def(code, f"{prefix}ZetaExact") == parse_q(d["zeta_exact"], f"{cert_fn}.zeta_exact"), f"Sync FAIL: {prefix}ZetaExact mismatch in {lean_fn}")
            check(_parse_lean_q_def(code, f"{prefix}XMax") == parse_q(d["x_max"], f"{cert_fn}.x_max"), f"Sync FAIL: {prefix}XMax mismatch in {lean_fn}")
            check(_parse_lean_nat_def(code, f"{prefix}J0") == int(d["J0"]), f"Sync FAIL: {prefix}J0 mismatch in {lean_fn}")
            s_max_exp = Fraction(1, (2 * int(d["J0"]) + 1) ** 2)
            # Strictly parse ALL Region I batches bound to `{prefix}_reg1_{ch_name}_all_ok`
            for ch_name, spin_map in d["reg1"].items():
                lean_spins = _parse_lean_frs_reg1_channel(code, prefix, ch_name)
                exp_spins = {}
                for j_str, ints in spin_map.items():
                    exp_spins[int(j_str)] = [
                        (parse_q(it["a"]), parse_q(it["b"]), int(it["extra"]), [int(v) for v in it["poly"]])
                        for it in ints
                    ]
                    total_r1_checked += len(ints)
                check(set(lean_spins.keys()) == set(exp_spins.keys()), f"Sync FAIL: Region I {ch_name} spin-set mismatch in {lean_fn}")
                for j_val, exp_ints in exp_spins.items():
                    check(lean_spins[j_val] == exp_ints, f"Sync FAIL: Region I {ch_name} spin J={j_val} mismatch in {lean_fn}")
            # Verify ALL Region II b0, positive root lower bounds, & conservative totCUb upper bounds (lean >= json)
            for ch_name, r2 in d["reg2"].items():
                b0_val = int(r2["b0"])
                check(_parse_lean_nat_def(code, f"{prefix}Reg2_{ch_name}_b0") == b0_val, f"Sync FAIL: {prefix}Reg2_{ch_name}_b0 mismatch in {lean_fn}")
                tot_c_lean = _parse_lean_q_def(code, f"{prefix}Reg2_{ch_name}_totCUb")
                tot_c_json = parse_q(r2["tot_c"], f"{cert_fn}.reg2.{ch_name}.tot_c")
                check(tot_c_lean >= tot_c_json, f"Sync FAIL: {prefix}Reg2_{ch_name}_totCUb ({tot_c_lean}) < JSON tot_c ({tot_c_json}) in {lean_fn}")
                b0_pow32_lean = _parse_lean_q_def(code, f"{prefix}Reg2_{ch_name}_b0Pow32Lo")
                check(b0_pow32_lean > 0 and b0_pow32_lean * b0_pow32_lean <= b0_val ** 3, f"Sync FAIL: invalid {prefix}Reg2_{ch_name}_b0Pow32Lo ({b0_pow32_lean}) in {lean_fn}")
                total_r2_checked += 1
            # Verify ALL linked Reg3BoxCert endpoints, dy, and full matrix rows 0..dx
            for ch_name, r3 in d["reg3"].items():
                lean_boxes = _extract_lean_reg3_boxes(code, f"{prefix}Reg3_{ch_name}_boxes")
                check(len(lean_boxes) == len(r3["boxes"]), f"Sync FAIL: Reg3 box count mismatch in {prefix}Reg3_{ch_name}_boxes")
                for bi, (bx, lbx) in enumerate(zip(r3["boxes"], lean_boxes)):
                    bname = f"{prefix}Reg3_{ch_name}_box{bi}"
                    lx0, lx1, ls0, ls1, ldy, lmat_name = lbx
                    check(lx0 == parse_q(bx["x0"]) and lx1 == parse_q(bx["x1"]), f"Sync FAIL: Reg3 x-domain mismatch in {bname} ({lean_fn})")
                    check(ls0 == 0 and ls1 == s_max_exp, f"Sync FAIL: Reg3 s-domain mismatch in {bname} ({lean_fn})")
                    check(ldy == int(bx["dy_comp"]) and lmat_name == bname, f"Sync FAIL: Reg3 dy/mat binding mismatch in {bname} ({lean_fn})")
                    lean_mat = _extract_lean_poly2_matrix(code, bname)
                    exp_mat = [[int(v) for v in row] for row in bx["A_int_comp"]]
                    check(lean_mat == exp_mat, f"Sync FAIL: full matrix mismatch in {bname} ({lean_fn})")
                    total_r3_boxes_checked += 1
                    total_r3_rows_checked += len(exp_mat)
        else:
            check(_parse_lean_q_def(code, f"{prefix}CPhiExact") == parse_q(d["C_phi_exact"], f"{cert_fn}.C_phi_exact"), f"Sync FAIL: {prefix}CPhiExact mismatch in {lean_fn}")
            check(_parse_lean_nat_def(code, f"{prefix}LII") == int(d["l_II"]), f"Sync FAIL: {prefix}LII mismatch in {lean_fn}")
            check(_parse_lean_nat_def(code, f"{prefix}L0") == int(d["l0"]), f"Sync FAIL: {prefix}L0 mismatch in {lean_fn}")
            b0_val = int(d["b0"])
            check(_parse_lean_nat_def(code, f"{prefix}B0") == b0_val, f"Sync FAIL: {prefix}B0 mismatch in {lean_fn}")
            s_max_exp = Fraction(1, (2 * int(d["l0"]) + 1) ** 2)
            # Strictly parse ALL 73 STU Region I batches bound to `scSTU_reg1_all_ok` & `scSTU_reg1_spin_coverage`
            lean_stu_spins = _parse_lean_stu_reg1_all(code)
            exp_stu_spins = {}
            for l_str, sp in d["reg1"].items():
                exp_stu_spins[int(l_str)] = (
                    parse_q(sp["x_top"]),
                    [(parse_q(it["a"]), parse_q(it["b"]), int(it["extra"]), [int(v) for v in it["poly"]]) for it in sp["intervals"]],
                )
                total_r1_checked += len(sp["intervals"])
            check(set(lean_stu_spins.keys()) == set(exp_stu_spins.keys()), "Sync FAIL: STU Region I spin-set mismatch across Reg1 shards")
            for l_val, exp_val in exp_stu_spins.items():
                check(lean_stu_spins[l_val] == exp_val, f"Sync FAIL: STU Region I spin l={l_val} mismatch across Reg1 shards")
            # Verify BOTH Region II conservative upper bounds + positive root lower bounds
            c_half_lean = _parse_lean_q_def(code, f"{prefix}Reg2CHalfUb")
            c_32_lean = _parse_lean_q_def(code, f"{prefix}Reg2C32Ub")
            c_half_json = parse_q(d["reg2"]["C_half"], f"{cert_fn}.reg2.C_half")
            c_32_json = parse_q(d["reg2"]["C_32"], f"{cert_fn}.reg2.C_32")
            check(c_half_lean >= c_half_json, f"Sync FAIL: {prefix}Reg2CHalfUb ({c_half_lean}) < JSON C_half ({c_half_json})")
            check(c_32_lean >= c_32_json, f"Sync FAIL: {prefix}Reg2C32Ub ({c_32_lean}) < JSON C_32 ({c_32_json})")
            sb0_lean = _parse_lean_q_def(code, f"{prefix}Reg2SqrtB0Lo")
            b032_lean = _parse_lean_q_def(code, f"{prefix}Reg2B0Pow32Lo")
            check(sb0_lean > 0 and sb0_lean * sb0_lean <= b0_val, f"Sync FAIL: invalid {prefix}Reg2SqrtB0Lo ({sb0_lean})")
            check(b032_lean > 0 and b032_lean * b032_lean <= b0_val ** 3, f"Sync FAIL: invalid {prefix}Reg2B0Pow32Lo ({b032_lean})")
            total_r2_checked += 2
            # Verify ALL linked Reg3BoxCert endpoints, dy, and full matrix rows 0..dx
            lean_boxes = _extract_lean_reg3_boxes(code, f"{prefix}Reg3_boxes")
            check(len(lean_boxes) == len(d["reg3"]["boxes"]), f"Sync FAIL: Reg3 box count mismatch in {prefix}Reg3_boxes")
            for bi, (bx, lbx) in enumerate(zip(d["reg3"]["boxes"], lean_boxes)):
                bname = f"{prefix}Reg3_box{bi}"
                lx0, lx1, ls0, ls1, ldy, lmat_name = lbx
                check(lx0 == parse_q(bx["x0"]) and lx1 == parse_q(bx["x1"]), f"Sync FAIL: Reg3 x-domain mismatch in {bname} ({lean_fn})")
                check(ls0 == 0 and ls1 == s_max_exp, f"Sync FAIL: Reg3 s-domain mismatch in {bname} ({lean_fn})")
                check(ldy == int(bx["dy_comp"]) and lmat_name == bname, f"Sync FAIL: Reg3 dy/mat binding mismatch in {bname} ({lean_fn})")
                lean_mat = _extract_lean_poly2_matrix(code, bname)
                exp_mat = [[int(v) for v in row] for row in bx["A_int_comp"]]
                check(lean_mat == exp_mat, f"Sync FAIL: full matrix mismatch in {bname} ({lean_fn})")
                total_r3_boxes_checked += 1
                total_r3_rows_checked += len(exp_mat)
        checked_mods += 1
    print(
        f"  [PASS] Lean 4.36.0 hygiene + strict literal-def JSON<->Lean sync verified across {checked_mods} cert modules "
        f"({len(all_lean_paths)} .lean files; GDen/GNums/MomLcm + interface bindings, {total_r1_checked} RegI ints, "
        f"{total_r2_checked} RegII conservative bounds + root checks, {total_r3_boxes_checked} linked RegIII boxes / {total_r3_rows_checked} matrix rows)."
    )


def verify_manov_eikonal_floor():
    """Exact-rational verification of the Manov / Rudin / Kolountzakis-Revesz eikonal floor (zeta_imp >= 32/3, C_phi >= 64).

    On the disk B_{1/2} (area pi/4) with normalized area measure dmu = (4/pi) d^2x and radial weight rho(x) = 1 - 3|x|^2:
      - Orthonormal radial basis e0 = 1, e1 = sqrt(192)(|x|^2 - 1/8) and linear basis l1 = 4 x1, l2 = 4 x2.
      - Radial 2x2 block of T_rho/(pi/4) has M_00 = 1/4, M_11 = 0, M_01^2 = 9/192 = 3/64.
      - Linear diagonal eigenvalues equal 6/16 = 3/8.
      - Characteristic polynomial of radial block: (lam - 3/8)(lam + 1/8) = lam^2 - (1/4) lam - 3/64 = 0.
      - Largest eigenvalue of T_rho is (pi/4)*(3/8) = 3*pi/32, giving F(0) >= 2*pi/(3*pi/32) = 64/3,
        zeta_imp = F(0)/2 >= 32/3, C_phi = 3*F(0) >= 64.
      - Exact attainment by f(x) = 2 - 8|x|^2 + (8/sqrt(3)) x1 on B_{1/2}:
        all moments are rational multiples of pi (and pi/sqrt(3) for x1), verified exactly below.
    """
    # 1. Exact radial & linear basis moments wrt normalized area measure dmu = 8 r dr on r in [0, 1/2]:
    # int_0^{1/2} 8 r^{2k+1} dr = 8 / ((2k+2) * 2^{2k+2}) -> k=0: 1; k=1: 1/8; k=2: 1/48; k=3: 1/256.
    def mu_r2k(k):
        return Fraction(8, (2 * k + 2) * (2 ** (2 * k + 2)))

    check(mu_r2k(0) == Fraction(1), "Manov floor: mu(1) != 1")
    check(mu_r2k(1) == Fraction(1, 8), "Manov floor: mu(r^2) != 1/8")
    check(mu_r2k(2) == Fraction(1, 48), "Manov floor: mu(r^4) != 1/48")
    # Norm squared of (r^2 - 1/8): mu(r^4) - 2*(1/8)*mu(r^2) + (1/64)*mu(1) = 1/48 - 1/32 + 1/64 = 1/192
    var_r2 = mu_r2k(2) - Fraction(1, 4) * mu_r2k(1) + Fraction(1, 64) * mu_r2k(0)
    check(var_r2 == Fraction(1, 192), "Manov floor: Var(r^2) != 1/192")
    # Norm squared of 4*x1: 16 * (1/2) * mu(r^2) = 8 * (1/8) = 1
    norm_l1_sq = Fraction(16) * Fraction(1, 2) * mu_r2k(1)
    check(norm_l1_sq == Fraction(1), "Manov floor: ||4 x1||^2 != 1")

    # 2. Exact 2x2 radial block M = [[1/4, -3/sqrt(192)], [-3/sqrt(192), 0]] and linear block (3/8) I_2
    m00 = Fraction(1) - Fraction(6) * mu_r2k(1)
    m01_sq = Fraction(9) * var_r2
    m11 = Fraction(0)
    lam_lin = Fraction(6) * Fraction(1, 16)
    lam_max = Fraction(3, 8)
    lam_min = Fraction(-1, 8)
    check(m00 == Fraction(1, 4) and m01_sq == Fraction(3, 64) and lam_lin == lam_max, "Manov floor: operator block mismatch")
    check(lam_max + lam_min == m00 + m11 and lam_max * lam_min == m00 * m11 - m01_sq, "Manov floor: radial eigenvalue identity failed")

    # 3. Resulting sharp lower bounds: F(0) >= 2 / ((1/4)*lam_max) = 64/3
    area_over_pi = Fraction(1, 4)
    F0_floor = Fraction(2) / (area_over_pi * lam_max)
    zeta_imp_floor = F0_floor / Fraction(2)
    c_phi_floor = Fraction(3) * F0_floor
    check(F0_floor == Fraction(64, 3) and zeta_imp_floor == Fraction(32, 3) and c_phi_floor == Fraction(64), "Manov floor constants mismatch")

    # 4. Exact attainment by f(x) = 2 - 8 r^2 + c x1 with c^2 = 64/3 on B_{1/2} (all integrals divided by pi)
    # int_{B_{1/2}} r^{2k} d^2x / pi = (1/4) * mu_r2k(k)
    I_f_pi = area_over_pi * (Fraction(2) * mu_r2k(0) - Fraction(8) * mu_r2k(1))
    I_r2f_pi = area_over_pi * (Fraction(2) * mu_r2k(1) - Fraction(8) * mu_r2k(2))
    c_sq = Fraction(64, 3)
    # (int_{B_{1/2}} x1 f d^2x / pi)^2 = c^2 * (area_over_pi * (1/2) * mu_r2k(1))^2
    I_x1f_pi_sq = c_sq * ((area_over_pi * Fraction(1, 2) * mu_r2k(1)) ** 2)
    # Second moment of F = f * tilde{f} (divided by pi^2): 2 * I_r2f_pi * I_f_pi - 2 * I_x1f_pi_sq
    M2_F_pi2 = Fraction(2) * I_r2f_pi * I_f_pi - Fraction(2) * I_x1f_pi_sq
    check(I_f_pi == Fraction(1, 4) and I_r2f_pi == Fraction(1, 48) and I_x1f_pi_sq == Fraction(1, 192), "Manov attainment moments mismatch")
    check(M2_F_pi2 == Fraction(0), "Manov attainment second moment != 0")
    # L^2 norm squared of f (divided by pi): int (2 - 8 r^2)^2 + c^2 int x1^2
    I_f2_pi = area_over_pi * (
        Fraction(4) * mu_r2k(0) - Fraction(32) * mu_r2k(1) + Fraction(64) * mu_r2k(2)
        + c_sq * Fraction(1, 2) * mu_r2k(1)
    )
    check(I_f2_pi == Fraction(2, 3), "Manov attainment ||f||_2^2 / pi != 2/3")
    F0_attained = Fraction(2) * I_f2_pi / (I_f_pi * I_f_pi)
    check(F0_attained == F0_floor, "Manov attainment F(0) != 64/3")
    print(f"  [PASS] Manov/Rudin/KR exact eikonal floor verified: F(0) >= 64/3, zeta_imp >= 32/3, C_phi >= 64 (exact attainment verified).")


def main(cert_dir=CERT_DIR, require_stu=True):
    print("=" * 72)
    print("EftGrav4DStripped1Loop — Exact-Rational Certificate Verifier (python3 -B -O)")
    print("=" * 72)
    verify_manov_eikonal_floor()
    cert_map = {}
    frs_files = [
        "cert_stripped_scalar_fixedt.json",
        "cert_stripped_photon_1loop.json",
        "cert_stripped_grav4h_1loop.json",
        "cert_stripped_photon_1loop_imp.json",
        "cert_stripped_grav4h_1loop_imp.json",
    ]
    for fn in frs_files:
        p = os.path.join(cert_dir, fn)
        check(os.path.exists(p), f"Missing FRS cert: {p}")
        cert_map[fn] = verify_frs_cert(p)

    stu_path = os.path.join(cert_dir, "cert_stripped_scalar_stu.json")
    if os.path.exists(stu_path):
        cert_map["cert_stripped_scalar_stu.json"] = verify_stu_cert(stu_path)
    elif require_stu:
        raise VerificationError(f"Missing STU scalar cert: {stu_path}")

    verify_lean_sync(cert_map)
    print("\n[VERIFICATION SUCCEEDED] All exact-rational certificates & Lean sync verified with zero floating-point decision gates and 0 bare asserts.")


if __name__ == "__main__":
    main()
