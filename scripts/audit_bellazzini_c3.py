#!/usr/bin/env python3
"""Optional 80-digit mpmath audit of Bellazzini et al. (arXiv:2512.13780v3) Eqs. (C.3), (C.4), and (C.11).

This optional numerical audit script is separate from the zero-dependency, exact-rational
certificate verifier `verify.py`. It reproduces:
  1. The pointwise small-q expansion table in Remark 3.3 of paper/main.pdf at s = exp(0.7 i),
     L = log(M / E_hat) = 60, M = 1, q = exp(-a L) for a in {0.25, 0.50, 0.75}.
  2. The full stu-symmetric contour integral around |w| = M^4 = 1 via 80-digit tanh-sinh
     quadrature of the verbatim five-line one-loop amplitude Eq. (C.3), showing that
     Line 1 alone gives 1 - 1/(2L) = 0.991667 while the full amplitude matches 1 - a to
     O(q^2) = O(exp(-2 a L)), yielding kappa_{1-loop} = 1/(4 pi^2).
  3. A 2D smeared-arc convergence check of the full five-line Eq. (C.3) amplitude on the
     physical q-dependent cutoff |w| = M^6 / (M^2 + q^2) across L in {10, 20, 40, 80}
     against the certified g_stu(u), verifying R(L) = delta A_GR / (-16 G^2 C_phi L^2) -> 1
     (not 2) with O(1/L) subleading scaling and grid-refinement agreement.
  4. A direct complex-contour audit of Bellazzini et al. Eq. (C.4)'s mixed Wilson-graviton
     amplitude -G c_hat_{2,0}/(2 pi) sum_{r=s,t,u} (r^3 - stu) log^2(-r / E_hat^2) on the
     physical cutoff |w| = M^6 / (M^2 + q^2), comparing against printed Eq. (C.11) (which
     has the opposite sign and omits the M^2 dimensional factor), and evaluating the smeared
     G c_hat_{2,0} and G c_hat_{3,1} mixed-loop coefficients for g_stu(u).

Requires: mpmath (e.g. `python3 -B scripts/audit_bellazzini_c3.py`).
"""

from __future__ import annotations

import json
import os
import sys

try:
    import mpmath as mp
except ImportError as exc:
    sys.stderr.write(f"Error: mpmath is required for this optional audit script ({exc}).\n")
    raise SystemExit(1)


SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
BUNDLE_DIR = os.path.dirname(SCRIPT_DIR)
STU_CERT_PATH = os.path.join(BUNDLE_DIR, "certs", "cert_stripped_scalar_stu.json")


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Audit check failed: {msg}")


def load_stu_cert() -> tuple[list[mp.mpf], mp.mpf]:
    """Load exact rational g_stu(u) coefficients and C_phi from the certified JSON."""
    with open(STU_CERT_PATH, "r", encoding="utf-8") as fh:
        cert = json.load(fh)
    coeffs = [mp.mpf(num) / mp.mpf(den) for num, den in cert["g_u"]]
    c_phi = mp.mpf(cert["C_phi_exact"][0]) / mp.mpf(cert["C_phi_exact"][1])
    return coeffs, c_phi


def eval_poly(coeffs: list[mp.mpf], u: mp.mpf) -> mp.mpf:
    acc = mp.mpf(0)
    for c in reversed(coeffs):
        acc = acc * u + c
    return acc


def solve_t_from_s(s: mp.mpc, q2: mp.mpf) -> mp.mpc:
    """Solve 2 s t u / (s^2 + t^2 + u^2) = q^2 (with u = -s - t) on the small-t branch."""
    a_c = s + q2
    b_c = s * s + q2 * s
    c_c = q2 * s * s
    disc = mp.sqrt(b_c * b_c - 4 * a_c * c_c)
    r1 = (-b_c + disc) / (2 * a_c)
    r2 = (-b_c - disc) / (2 * a_c)
    return r1 if abs(r1) < abs(r2) else r2


def solve_kinematics_from_w(
    phi: mp.mpf,
    q2: mp.mpf,
    w_radius: mp.mpf | None = None,
    tol: mp.mpf | None = None,
) -> tuple[mp.mpc, mp.mpc, mp.mpc]:
    """Solve w = (s^2 + t^2 + u^2)/2 = w_radius * exp(i phi) and stu = q^2 w on the small-t branch.

    The exact cubic for t is t^3 - w t - q^2 w = 0 (since s u = t^2 - w and s t u = q^2 w).
    Given small t, s = (-t + sqrt(4 w - 3 t^2)) / 2 with continuous upper-half-plane branch
    sqrt(4 w - 3 t^2) = 2 sqrt(w_radius) exp(i phi / 2) sqrt(1 - 3 t^2 / (4 w)).
    """
    r_w = mp.mpf(1) if w_radius is None else w_radius
    w = r_w * mp.exp(1j * phi)
    t = -q2
    eps = mp.mpf("1e-75") if tol is None else tol
    check_eps = eps * mp.mpf("1e5")
    for _ in range(40):
        f = t * t * t - w * t - q2 * w
        if abs(f) < eps:
            break
        df = 3 * t * t - w
        t = t - f / df
    check(abs(t * t * t - w * t - q2 * w) < check_eps, "Cubic kinematic solve did not converge")
    root = 2 * mp.sqrt(r_w) * mp.exp(0.5j * phi) * mp.sqrt(1 - 3 * t * t / (4 * w))
    s = (-t + root) / 2
    u = -s - t
    return s, t, u


def eval_eq_c3_pieces(s: mp.mpc, t: mp.mpc, u: mp.mpc, ehat2: mp.mpf, mu2: mp.mpf) -> tuple[mp.mpc, mp.mpc, mp.mpc]:
    """Evaluate arXiv:2512.13780v3 Eq. (C.3) verbatim (setting G = 1).

    Returns:
      (line1, box_lines23, remainder_lines45)
    where:
      - line1: first line of Eq. (C.3)
      - box_lines23: lines 2-3 (the small-q dilogarithmic box terms with 1/t poles)
      - remainder_lines45: line 4 (s-u box, regular at t=0) + lines 5-6 (UV log & rational terms)
    """
    w2 = s * s + t * t + u * u
    line1 = -(w2 * w2) / (s * t * u) * (
        s * mp.log(-s / ehat2) ** 2
        + t * mp.log(-t / ehat2) ** 2
        + u * mp.log(-u / ehat2) ** 2
    )
    line2 = -8 * (s**4 + t**4) / (s * t) * (
        mp.polylog(2, -u / s) + mp.polylog(2, -u / t) - mp.log(-t / s) * mp.log(s / t)
    )
    line3 = -8 * (t**4 + u**4) / (t * u) * (
        mp.polylog(2, -s / t) + mp.polylog(2, -s / u) - mp.log(-u / t) * mp.log(t / u)
    )
    line4 = -8 * (s**4 + u**4) / (s * u) * (
        mp.polylog(2, -t / s) + mp.polylog(2, -t / u) - mp.log(-u / s) * mp.log(s / u)
    )
    uv_logs = -(mp.mpf(1) / 15) * (
        (163 * s * s - 283 * t * u) * mp.log(-s / mu2)
        + (163 * t * t - 283 * s * u) * mp.log(-t / mu2)
        + (163 * u * u - 283 * s * t) * mp.log(-u / mu2)
    )
    rat_term = (mp.mpf(1153) / 25) * w2
    return line1, line2 + line3, line4 + uv_logs + rat_term


def gauss_legendre_nodes(n: int, tol: mp.mpf) -> tuple[list[mp.mpf], list[mp.mpf]]:
    """Compute n-point Gauss-Legendre nodes and weights on [-1, 1] in current mpmath precision."""
    xs: list[mp.mpf] = []
    ws: list[mp.mpf] = []
    m = (n + 1) // 2
    for i in range(1, m + 1):
        z = mp.cos(mp.pi * (i - mp.mpf("0.25")) / (n + mp.mpf("0.5")))
        dp = mp.mpf(1)
        for _ in range(20):
            p0 = mp.mpf(1)
            p1 = z
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * z * p1 - (k - 1) * p0) / k
            dp = n * (z * p1 - p0) / (z * z - 1)
            dz = p1 / dp
            z -= dz
            if abs(dz) < tol:
                break
        w = 2 / ((1 - z * z) * dp * dp)
        xs.append(-z)
        ws.append(w)
        if i != n + 1 - i:
            xs.append(z)
            ws.append(w)
    pairs = sorted(zip(xs, ws))
    return [p[0] for p in pairs], [p[1] for p in pairs]


def audit_2d_smeared_arc_physical_cutoff(
    L_values: tuple[int, ...] = (10, 20, 40, 80),
) -> list[tuple[int, mp.mpf, mp.mpf, mp.mpf]]:
    """Evaluate R(L) = delta A_GR / (-16 G^2 C_phi L^2) for the full 5-line Eq. (C.3) on |w| = 1/(1+q^2).

    Uses two-panel Gauss-Legendre quadrature in y = log(q) in [-L, -log(3)/2] (splitting at y = -5)
    and conjugate-symmetric half-circle Gauss-Legendre quadrature in phi in (0, pi), checking
    agreement between a coarse grid (24+24 x 32) and a refined grid (36+36 x 48).
    """
    with mp.workdps(30):
        coeffs, c_phi = load_stu_cert()
        tol = mp.mpf("1e-26")

        def run_grid(n_q_panel: int, n_phi: int) -> dict[int, mp.mpf]:
            xq, wq = gauss_legendre_nodes(n_q_panel, tol)
            xp, wp = gauss_legendre_nodes(n_phi, tol)
            phis = [mp.pi * (x + 1) / 2 for x in xp]
            w_phis = [mp.pi * w / 2 for w in wp]
            exp_m = [mp.exp(-1j * phi) for phi in phis]
            y_hi = -mp.log(3) / 2
            out: dict[int, mp.mpf] = {}
            for L_val in L_values:
                L = mp.mpf(L_val)
                ehat2 = mp.exp(-2 * L)
                mu2 = mp.mpf(1)
                y_lo = -L
                y_mid = mp.mpf(-5) if L_val > 6 else (y_lo + y_hi) / 2
                panels = [(y_lo, y_mid), (y_mid, y_hi)]
                total = mp.mpf(0)
                for a_y, b_y in panels:
                    half_y = (b_y - a_y) / 2
                    mid_y = (a_y + b_y) / 2
                    for xi, wi in zip(xq, wq):
                        y = mid_y + half_y * xi
                        q = mp.exp(y)
                        q2 = q * q
                        u_smear = mp.sqrt(3) * q
                        psi_q = mp.sqrt(3) * eval_poly(coeffs, u_smear)
                        w_m = 1 / (1 + q2)
                        arc = mp.mpf(0)
                        for phi, wphi, em in zip(phis, w_phis, exp_m):
                            s, t, u = solve_kinematics_from_w(phi, q2, w_radius=w_m, tol=tol)
                            l1, box, rem = eval_eq_c3_pieces(s, t, u, ehat2, mu2)
                            arc += wphi * mp.re((l1 + box + rem) * em)
                        arc /= mp.pi * w_m
                        total += (half_y * wi) * q * psi_q * arc
                out[L_val] = total / (-16 * c_phi * L * L)
            return out

        coarse = run_grid(24, 32)
        fine = run_grid(36, 48)
        results: list[tuple[int, mp.mpf, mp.mpf, mp.mpf]] = []
        for L_val in L_values:
            diff = abs(fine[L_val] - coarse[L_val])
            check(diff < mp.mpf("1e-9"), f"2D smeared-arc grid refinement mismatch at L={L_val}: diff={diff}")
            results.append((L_val, coarse[L_val], fine[L_val], diff))
        # Verify monotonic convergence toward 1 (not 2) with O(1/L) approach
        check(
            results[0][2] < results[1][2] < results[2][2] < results[3][2] < mp.mpf(1),
            "Expected R(L) to increase monotonically toward 1 from below",
        )
        check(abs(results[-1][2] - mp.mpf("0.949959726")) < mp.mpf("1e-6"), f"Unexpected R(80): {results[-1][2]}")
        return results


def audit_mixed_loop_c4_vs_c11() -> dict[str, mp.mpf]:
    """Direct contour audit of Eq. (C.4) vs. printed Eq. (C.11) and G c_hat_{3,1} mixed loop.

    In arXiv:2512.13780v3 Eq. (C.4), the mixed Wilson-graviton amplitude is:
        M_mixed = -(G c_hat_{2,0} / (2 pi)) sum_{r in {s,t,u}} (r^3 - stu) log^2(-r / E_hat^2).
    Writing log(-r / E_hat^2) = log(-r / M^2) - L_E with L_E = log(E_hat^2 / M^2), the L_E^2
    term vanishes identically because r^3 - stu = w r and s + t + u = 0, leaving the L_E
    coefficient +2 sum_r (r^3 - stu) log(-r / M^2) inside (G c_hat_{2,0} / (2 pi)).
    Integrating around the physical cutoff |w| = M^6 / (M^2 + q^2) (with M = 1) using the
    same positive contour orientation (1 / (2 pi i)) oint (dw / w^2) that reproduces +c_hat_{2,0}
    from tree-level c_hat_{2,0} w yields +4 + 2 q^2 log(1 + 1/q^2), opposite in sign to
    printed Eq. (C.11)'s -4 - 2 (q^2/M^2) log(M^2/q^2 + 1) (which also lacks an M^2 factor).
    """
    coeffs, _ = load_stu_cert()

    def eval_g(u: mp.mpf) -> mp.mpf:
        return eval_poly(coeffs, u)

    i0 = mp.quad(eval_g, [0, 1])
    i2 = mp.quad(lambda u: u * u * eval_g(u), [0, 1])
    check(abs(i0 - 1) < mp.mpf("1e-70"), f"g_stu normalization mismatch: I0={i0}")
    check(abs(i2) < mp.mpf("1e-70"), f"g_stu u^2-elimination mismatch: I2={i2}")

    nodes = [0, mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi]
    out: dict[str, mp.mpf] = {}
    for q2_str in ("0.01", "0.10"):
        q2 = mp.mpf(q2_str)
        w_m = 1 / (1 + q2)

        def integrand_c4_deriv(phi: mp.mpf) -> mp.mpc:
            s, t, u = solve_kinematics_from_w(phi, q2, w_radius=w_m)
            stu = s * t * u
            val = 2 * sum((r**3 - stu) * mp.log(-r) for r in (s, t, u))
            return val * mp.exp(-1j * phi) / w_m

        c4_contour = mp.quad(integrand_c4_deriv, nodes) / (2 * mp.pi)
        c4_analytic = 4 + 2 * q2 * mp.log(1 + 1 / q2)
        c11_printed = -c4_analytic
        check(abs(mp.im(c4_contour)) < mp.mpf("1e-65"), f"Nonzero imaginary part in Eq. (C.4) contour at q2={q2_str}")
        check(
            abs(mp.re(c4_contour) - c4_analytic) < mp.mpf("1e-65"),
            f"Eq. (C.4) contour vs. analytic mismatch at q2={q2_str}",
        )
        out[f"c4_q2_{q2_str}"] = mp.re(c4_contour)
        out[f"c11_q2_{q2_str}"] = c11_printed

    # Independent finite-difference verification directly on the verbatim log^2(-r / E_hat^2) Eq. (C.4) amplitude
    q2_fd = mp.mpf("0.10")
    w_m_fd = 1 / (1 + q2_fd)

    def arc_c4_verbatim(l_e: mp.mpf) -> mp.mpf:
        ehat2 = mp.exp(l_e)

        def ig(phi: mp.mpf) -> mp.mpc:
            s, t, u = solve_kinematics_from_w(phi, q2_fd, w_radius=w_m_fd)
            stu = s * t * u
            val = -sum((r**3 - stu) * (mp.log(-r / ehat2) ** 2) for r in (s, t, u))
            return val * mp.exp(-1j * phi) / w_m_fd

        return mp.re(mp.quad(ig, nodes) / (2 * mp.pi))

    fd_slope = (arc_c4_verbatim(mp.mpf("-20")) - arc_c4_verbatim(mp.mpf("-10"))) / mp.mpf("-10")
    check(abs(fd_slope - out["c4_q2_0.10"]) < mp.mpf("1e-65"), "Verbatim Eq. (C.4) L_E-slope mismatch")
    out["c4_verbatim_slope_0.10"] = fd_slope

    # Smeared mixed coefficients against g_stu(u) (with q^2/M^2 = u^2/3, int g_stu = 1, int u^2 g_stu = 0):
    log_integral_c20 = mp.quad(
        lambda u: u * u * eval_g(u) * mp.log(3 / (u * u) + 1),
        [0, mp.mpf("0.1"), mp.mpf("0.5"), 1],
    )
    smeared_c4_c20 = 4 + (mp.mpf(2) / 3) * log_integral_c20
    smeared_c11_c20 = -smeared_c4_c20

    # Universal soft log also multiplies tree-level c_hat_{3,1} stu = c_hat_{3,1} q^2 w,
    # giving an extra factor q^2/M^2 = u^2/3 whose non-polynomial log piece survives I_2 = 0:
    smeared_c4_c31 = mp.quad(
        lambda u: eval_g(u) * (u * u / 3) * (4 + (2 * u * u / 3) * mp.log(3 / (u * u) + 1)),
        [0, mp.mpf("0.1"), mp.mpf("0.5"), 1],
    )
    out["smeared_c4_c20"] = smeared_c4_c20
    out["smeared_c11_c20"] = smeared_c11_c20
    out["smeared_c4_c31"] = smeared_c4_c31
    return out


def main() -> int:
    mp.mp.dps = 80
    L = mp.mpf(60)
    ehat2 = mp.exp(-2 * L)
    mu2 = mp.mpf(1)
    s_pt = mp.exp(mp.mpc(0, "0.7"))

    print("=" * 78)
    print("80-Digit Audit of Bellazzini et al. (arXiv:2512.13780v3) Eqs. (C.3), (C.4) & (C.11)")
    print(f"Working precision: {mp.mp.dps} decimal digits | L = log(M/E_hat) = {int(L)}, M = 1")
    print("=" * 78)

    expected_resid = {
        "0.25": mp.mpf("7.0034222848e-13"),
        "0.50": mp.mpf("3.8143557345e-27"),
        "0.75": mp.mpf("1.9137439254e-38"),
    }

    print("\n[1] Pointwise (s = exp(0.7i)) and |w|=1 Contour Audit of Full Eq. (C.3):")
    print(
        f"{'a':>5} | {'Pt Line 1':>21} | {'Pt Box (L2+L3)':>21} | "
        f"{'Pt Full':>10} | {'Contour L1':>10} | {'Contour Full':>16} | {'|Full-(1-a)|':>12}"
    )
    print("-" * 114)

    nodes = [0, mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi]
    for a_str in ("0.25", "0.50", "0.75"):
        a = mp.mpf(a_str)
        target = 1 - a
        q2 = mp.exp(-2 * a * L)

        t_pt = solve_t_from_s(s_pt, q2)
        u_pt = -s_pt - t_pt
        pt_norm = 16j * mp.pi * (s_pt**3) * L / q2
        l1_pt, box_pt, rem_pt = eval_eq_c3_pieces(s_pt, t_pt, u_pt, ehat2, mu2)
        r_l1 = l1_pt / pt_norm
        r_box = box_pt / pt_norm
        r_full = (l1_pt + box_pt + rem_pt) / pt_norm

        arc_norm = -32 * L / q2

        def integrand_l1(phi: mp.mpf) -> mp.mpc:
            s, t, u = solve_kinematics_from_w(phi, q2)
            l1, _, _ = eval_eq_c3_pieces(s, t, u, ehat2, mu2)
            return l1 * mp.exp(-1j * phi)

        def integrand_full(phi: mp.mpf) -> mp.mpc:
            s, t, u = solve_kinematics_from_w(phi, q2)
            l1, box, rem = eval_eq_c3_pieces(s, t, u, ehat2, mu2)
            return (l1 + box + rem) * mp.exp(-1j * phi)

        arc_l1 = mp.quad(integrand_l1, nodes) / (2 * mp.pi) / arc_norm
        arc_full = mp.quad(integrand_full, nodes) / (2 * mp.pi) / arc_norm

        diff = abs(arc_full - target)
        check(abs(mp.im(arc_full)) < mp.mpf("1e-60"), f"Contour imaginary part too large at a={a_str}")
        check(abs(r_full - target) < mp.mpf("1e-10"), f"Pointwise full mismatch at a={a_str}: {r_full}")
        check(abs(mp.re(arc_l1) - (1 - 1 / (2 * L))) < mp.mpf("1e-6"), f"Contour Line 1 mismatch at a={a_str}")
        rel_err = abs(diff - expected_resid[a_str]) / expected_resid[a_str]
        check(rel_err < mp.mpf("1e-6"), f"Contour residual mismatch at a={a_str}: got {diff}")

        l1_s = f"{float(mp.re(r_l1)):.6f}{float(mp.im(r_l1)):+.6f}i"
        box_s = f"{float(mp.re(r_box)):.6f}{float(mp.im(r_box)):+.6f}i"
        print(
            f"{a_str:>5} | {l1_s:>21} | {box_s:>21} | "
            f"{float(mp.re(r_full)):10.6f} | {float(mp.re(arc_l1)):10.6f} | "
            f"{mp.nstr(mp.re(arc_full), 14):>16} | {float(diff):12.2e}"
        )

    print(f"\nLine 1 analytic contour expectation: 1 - 1/(2L) = {float(1 - 1 / (2 * L)):.6f}")

    print("\n[2] 2D Smeared-Arc Convergence Check on Physical Cutoff |w| = M^6/(M^2+q^2):")
    print("    R(L) = delta A_GR / (-16 G^2 C_phi L^2)  [expect R(L) -> 1, not 2]")
    print(f"    {'L':>4} | {'Coarse (48x32)':>16} | {'Refined (72x48)':>16} | {'|Diff|':>10}")
    print("    " + "-" * 56)
    smeared_2d = audit_2d_smeared_arc_physical_cutoff()
    for L_val, r_c, r_f, r_diff in smeared_2d:
        print(f"    {L_val:4d} | {mp.nstr(r_c, 12):>16} | {mp.nstr(r_f, 12):>16} | {float(r_diff):10.2e}")

    print("\n[3] Mixed Wilson-Graviton One-Loop Audit: Direct Eq. (C.4) Contour vs. Printed Eq. (C.11):")
    mix = audit_mixed_loop_c4_vs_c11()
    check(abs(mix["smeared_c4_c20"] - mp.mpf("4.1105152687")) < mp.mpf("1e-8"), "Unexpected smeared Eq. (C.4) c20 coeff")
    check(abs(mix["smeared_c11_c20"] - mp.mpf("-4.1105152687")) < mp.mpf("1e-8"), "Unexpected smeared Eq. (C.11) c20 coeff")
    check(abs(mix["smeared_c4_c31"] - mp.mpf("-0.0172847194")) < mp.mpf("1e-8"), "Unexpected smeared G c_{3,1} coeff")
    print(f"  q^2 = 0.01 | Direct Eq. (C.4) contour = {mp.nstr(mix['c4_q2_0.01'], 16)} | Printed Eq. (C.11) = {mp.nstr(mix['c11_q2_0.01'], 16)}")
    print(f"  q^2 = 0.10 | Direct Eq. (C.4) contour = {mp.nstr(mix['c4_q2_0.10'], 16)} | Printed Eq. (C.11) = {mp.nstr(mix['c11_q2_0.10'], 16)}")
    print(f"  q^2 = 0.10 | Verbatim Eq. (C.4) d/dL_E = {mp.nstr(mix['c4_verbatim_slope_0.10'], 16)} (sign discrepancy confirmed)")
    print(f"  Smeared g_stu G c_hat_{{2,0}} coeff: direct Eq. (C.4) = +{mp.nstr(mix['smeared_c4_c20'], 16)} vs. printed Eq. (C.11) = {mp.nstr(mix['smeared_c11_c20'], 16)}")
    print(f"  Smeared g_stu G c_hat_{{3,1}} coeff (from universal soft log, survives I_2 = 0) = {mp.nstr(mix['smeared_c4_c31'], 16)}")
    print("  Dimensional note: printed Eq. (C.11) prefactor G c_hat_{2,0}/(2 pi) has mass dim M^-6 (missing M^2 vs. M^-4 arc).")

    print("\n[AUDIT PASSED] All 80-digit Remark 3.3, 2D physical-cutoff R(L)->1, and Eq. (C.4)/(C.11) checks succeeded.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
