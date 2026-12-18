#!/usr/bin/env python3
"""
Independent Numerical Quadrature Cross-Check (Regions I, II, and III)
Directly compares our exact-rational Region I polynomials, Region II asymptotic
lower floors, and Region III 2D polynomials in certs/*.json against raw 256-node
Gauss-Legendre quadrature of the unreduced physical kernels
(scipy.special.eval_legendre / eval_jacobi) without reusing any builder/verifier
algebraic transformation.
"""
import json
import math
import os
from fractions import Fraction
import numpy as np
from scipy.special import eval_jacobi, eval_legendre

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(BASE_DIR, "certs")


def eval_poly1_f(coeffs_f, x):
    acc = 0.0
    for c in reversed(coeffs_f):
        acc = acc * x + c
    return acc


def eval_poly2_f(mat_f, u, v):
    acc = 0.0
    for row in reversed(mat_f):
        acc = acc * u + eval_poly1_f(row, v)
    return acc


def _check_finite(val, label):
    if not math.isfinite(val):
        raise RuntimeError(f"Non-finite value detected at {label}: {val!r}")
    return val


def main():
    t256, w256 = np.polynomial.legendre.leggauss(256)
    u = 0.5 * (t256 + 1.0)
    w = 0.5 * w256

    print("=" * 72)
    print("INDEPENDENT NUMERICAL QUADRATURE CROSS-CHECK (REGIONS I, II, AND III)")
    print("=" * 72)

    # 1. Cross-check all 5 fixed-t one-loop certificates (Regions I, II, and III)
    for fn in [
        "cert_stripped_scalar_fixedt.json",
        "cert_stripped_photon_1loop.json",
        "cert_stripped_grav4h_1loop.json",
        "cert_stripped_photon_1loop_imp.json",
        "cert_stripped_grav4h_1loop_imp.json",
    ]:
        with open(os.path.join(CERT_DIR, fn), "r", encoding="utf-8") as fh:
            d = json.load(fh)
        g_u = [c[0] / c[1] for c in d["g_u"]]
        g_vals = np.array([eval_poly1_f(g_u, ui) for ui in u])
        p_H = d["p_H"]
        J0 = d["J0"]
        w0 = d["w0_exact"][0] / d["w0_exact"][1]
        s_max = 1.0 / ((2 * J0 + 1) ** 2)
        max_r1_viol = -1e9
        worst_r1_loc = None
        max_r3_viol = -1e9
        max_r3_gap = 0.0
        min_r2_ratio = 1e9
        n_r1_pts = 0
        n_r2_pts = 0
        n_r3_pts = 0
        for h_ch in d["h_list"]:
            beta = 2 * h_ch
            ch = f"beta{beta}"
            spins = sorted(int(k) for k in d["reg1"][ch].keys())
            for J in [spins[0], spins[len(spins) // 3], spins[2 * len(spins) // 3], spins[-1]]:
                for it in d["reg1"][ch][str(J)]:
                    a = it["a"][0] / it["a"][1]
                    b = it["b"][0] / it["b"][1]
                    sc = float(it["scale"])
                    p_f = [v / sc for v in it["poly"]]
                    for t_loc in [0.0, 0.5, 1.0]:
                        x = a + (b - a) * t_loc
                        raw = _check_finite(
                            float(
                                np.sum(
                                    w
                                    * g_vals
                                    * eval_jacobi(J - h_ch, 0, beta, 1.0 - 2.0 * x * u**2)
                                    / ((1.0 - 0.5 * x * u**2) ** p_H)
                                )
                            ),
                            f"{fn} {ch} RegI raw J={J}",
                        )
                        cert_lb = _check_finite(eval_poly1_f(p_f, t_loc), f"{fn} {ch} RegI lb J={J}")
                        n_r1_pts += 1
                        if cert_lb < -1e-12:
                            raise RuntimeError(f"{fn} {ch} J={J}: cert_lb={cert_lb} < 0")
                        if cert_lb - raw > max_r1_viol:
                            max_r1_viol = cert_lb - raw
                            worst_r1_loc = (ch, J, x)
            # Region II spot-check: raw quadrature at representative b_eff >= b0 vs certified asymptotic floor
            r2 = d["reg2"][ch]
            b0 = r2["b0"]
            tot_c = r2["tot_c"][0] / r2["tot_c"][1]
            for b_test in [b0, b0 * 1.25, b0 * 2.0]:
                J_min = max(J0, int(math.ceil((b_test / math.sqrt(0.1) - 1.0) / 2.0)) + 2)
                if h_ch == 0 and J_min % 2 == 1:
                    J_min += 1
                for J in [J_min, J_min + 200]:
                    x = (b_test / (2 * J + 1)) ** 2
                    raw = _check_finite(
                        float(
                            np.sum(
                                w
                                * g_vals
                                * eval_jacobi(J - h_ch, 0, beta, 1.0 - 2.0 * x * u**2)
                                / ((1.0 - 0.5 * x * u**2) ** p_H)
                            )
                        ),
                        f"{fn} {ch} RegII raw J={J}",
                    )
                    r2_floor = _check_finite(w0 * (1.0 - tot_c / (b_test ** 1.5)) / (b_test ** 3), f"{fn} {ch} RegII floor")
                    if not (r2_floor > 0.0):
                        raise RuntimeError(f"{fn} {ch} RegII non-positive floor={r2_floor}")
                    n_r2_pts += 1
                    if raw < r2_floor:
                        raise RuntimeError(f"{fn} {ch} RegII J={J} b={b_test}: raw={raw} < floor={r2_floor}")
                    ratio = _check_finite(raw / r2_floor, f"{fn} {ch} RegII ratio")
                    if ratio < min_r2_ratio:
                        min_r2_ratio = ratio
            # Region III spot-check
            r3 = d["reg3"][ch]
            for J in [J0, J0 + 20, J0 + 100, J0 + 500]:
                if h_ch == 0 and J % 2 == 1:
                    J += 1
                s_val = 1.0 / ((2 * J + 1) ** 2)
                v_loc = s_val / s_max
                for bx in r3["boxes"]:
                    x0 = bx["x0"][0] / bx["x0"][1]
                    x1 = bx["x1"][0] / bx["x1"][1]
                    sc = float(bx["scale"])
                    A_comp = [[val / sc for val in row] for row in bx["A_int_comp"]]
                    A_full = [[val / sc for val in row] for row in bx["A_int"]]
                    eps_r3 = r3["eps_III"][0] / r3["eps_III"][1]
                    for u_loc in [0.1, 0.5, 0.9]:
                        X_val = x0 + (x1 - x0) * u_loc
                        x = X_val * s_val
                        if x > 0.1:
                            continue
                        raw = _check_finite(
                            float(
                                np.sum(
                                    w
                                    * g_vals
                                    * eval_jacobi(J - h_ch, 0, beta, 1.0 - 2.0 * x * u**2)
                                    / ((1.0 - 0.5 * x * u**2) ** p_H)
                                )
                            ),
                            f"{fn} {ch} RegIII raw J={J}",
                        )
                        cert_lb = _check_finite(eval_poly2_f(A_comp, u_loc, v_loc), f"{fn} {ch} RegIII lb J={J}")
                        cert_uncomp = _check_finite(eval_poly2_f(A_full, u_loc, v_loc) + eps_r3, f"{fn} {ch} RegIII uncomp J={J}")
                        n_r3_pts += 1
                        if cert_lb < -1e-12:
                            raise RuntimeError(f"{fn} {ch} RegIII J={J}: cert_lb={cert_lb} < 0")
                        if cert_lb - raw > max_r3_viol:
                            max_r3_viol = cert_lb - raw
                        if abs(cert_uncomp - raw) > max_r3_gap:
                            max_r3_gap = abs(cert_uncomp - raw)
        if n_r1_pts == 0 or n_r2_pts == 0 or n_r3_pts == 0:
            raise RuntimeError(f"{fn}: zero evaluated samples (r1={n_r1_pts}, r2={n_r2_pts}, r3={n_r3_pts})")
        if max_r1_viol > 1e-11 or max_r3_viol > 1e-11 or max_r3_gap > 1e-6:
            raise RuntimeError(
                f"{fn}: CROSS-CHECK FAIL! r1={max_r1_viol:.2e}, r3={max_r3_viol:.2e}, two_sided={max_r3_gap:.2e}"
            )
        print(
            f"  [OK] {fn}: RegI={max_r1_viol:+.2e} ({n_r1_pts} pts, worst={worst_r1_loc[0]}/J={worst_r1_loc[1]}/x={worst_r1_loc[2]:.4g}), "
            f"RegII min(raw/floor)={min_r2_ratio:.2f}x ({n_r2_pts} pts), "
            f"RegIII={max_r3_viol:+.2e} ({n_r3_pts} pts), two-sided |A_int+eps-raw|={max_r3_gap:.2e}"
        )

    # 2. Cross-check stu-symmetric scalar certificate (Regions I, II, and III)
    stu_path = os.path.join(CERT_DIR, "cert_stripped_scalar_stu.json")
    with open(stu_path, "r", encoding="utf-8") as fh:
        d = json.load(fh)
    g_u = [c[0] / c[1] for c in d["g_u"]]
    g_vals = np.array([eval_poly1_f(g_u, ui) for ui in u])
    l0 = d["l0"]
    b0 = d["b0"]
    c_II = d["reg2"]["c_II"][0] / d["reg2"]["c_II"][1]
    s_max_q = Fraction(1, (2 * l0 + 1) ** 2)
    max_r1_viol = -1e9
    worst_stu_r1 = None
    max_r3_viol = -1e9
    max_stu_gap = 0.0
    min_r2_ratio = 1e9
    n_r1_pts = 0
    n_r2_pts = 0
    n_r3_pts = 0
    spins = sorted(int(k) for k in d["reg1"].keys())
    for l in [spins[0], spins[10], spins[len(spins) // 2], spins[-1]]:
        for it in d["reg1"][str(l)]["intervals"]:
            a = it["a"][0] / it["a"][1]
            b = it["b"][0] / it["b"][1]
            sc = float(it["scale"])
            p_f = [v / sc for v in it["poly"]]
            for t_loc in [0.0, 0.5, 1.0]:
                x = a + (b - a) * t_loc
                z = np.sqrt(np.maximum(0.0, (1.0 - x * u**2) / (1.0 + x * u**2 / 3.0)))
                raw = _check_finite(float(np.sum(w * g_vals * (2.0 + x * u**2) * eval_legendre(l, z))), f"STU RegI raw l={l}")
                cert_lb = _check_finite(eval_poly1_f(p_f, t_loc), f"STU RegI lb l={l}")
                n_r1_pts += 1
                if cert_lb < -1e-12:
                    raise RuntimeError(f"STU RegI l={l}: cert_lb={cert_lb} < 0")
                if cert_lb - raw > max_r1_viol:
                    max_r1_viol = cert_lb - raw
                    worst_stu_r1 = (l, x)
    # Region II spot-check for STU (at representative b_eff >= b0 = 109)
    for b_test in [b0, 130.0, 200.0]:
        for l in [200, 400, 800]:
            x = 3.0 * (b_test / (2 * l + 1)) ** 2
            if x > 1.0:
                continue
            z = np.sqrt(np.maximum(0.0, (1.0 - x * u**2) / (1.0 + x * u**2 / 3.0)))
            raw = _check_finite(float(np.sum(w * g_vals * (2.0 + x * u**2) * eval_legendre(l, z))), f"STU RegII raw l={l}")
            r2_floor = _check_finite(c_II / (b_test ** 3), "STU RegII floor")
            if not (r2_floor > 0.0):
                raise RuntimeError(f"STU RegII non-positive floor={r2_floor}")
            n_r2_pts += 1
            if raw < r2_floor:
                raise RuntimeError(f"STU RegII l={l} b_eff={b_test}: raw={raw} < floor={r2_floor}")
            ratio = _check_finite(raw / r2_floor, "STU RegII ratio")
            if ratio < min_r2_ratio:
                min_r2_ratio = ratio
    # Region III spot-check for STU
    r3 = d["reg3"]
    for l in [l0, l0 + 40, l0 + 200, l0 + 1000]:
        s_val_q = Fraction(1, (2 * l + 1) ** 2)
        v_loc_q = s_val_q / s_max_q
        for st in r3["strips"]:
            eps_r3 = st["eps_III"][0] / st["eps_III"][1]
            for bx in st["boxes"]:
                x0_q = Fraction(bx["x0"][0], bx["x0"][1])
                x1_q = Fraction(bx["x1"][0], bx["x1"][1])
                sc_i = int(bx["scale"])
                A_comp = bx["A_int_comp"]
                A_full = bx["A_int"]
                for u_num in [1, 5, 9]:
                    u_loc_q = Fraction(u_num, 10)
                    X_tilde = float(x0_q + (x1_q - x0_q) * u_loc_q)
                    y_tilde = X_tilde * float(s_val_q)
                    x = 3.0 * y_tilde / (1.0 - y_tilde)
                    if x > 1.0:
                        continue
                    z = np.sqrt(np.maximum(0.0, (1.0 - x * u**2) / (1.0 + x * u**2 / 3.0)))
                    raw = _check_finite(float(np.sum(w * g_vals * (2.0 + x * u**2) * eval_legendre(l, z))), f"STU RegIII raw l={l}")
                    acc_c = Fraction(0)
                    for row in reversed(A_comp):
                        racc = Fraction(0)
                        for c in reversed(row):
                            racc = racc * v_loc_q + c
                        acc_c = acc_c * u_loc_q + racc
                    cert_lb = _check_finite(float(acc_c) / float(sc_i), f"STU RegIII lb l={l}")
                    acc_f = Fraction(0)
                    for row in reversed(A_full):
                        racc = Fraction(0)
                        for c in reversed(row):
                            racc = racc * v_loc_q + c
                        acc_f = acc_f * u_loc_q + racc
                    cert_uncomp = _check_finite(float(acc_f) / float(sc_i) + eps_r3, f"STU RegIII uncomp l={l}")
                    n_r3_pts += 1
                    if cert_lb < -1e-12:
                        raise RuntimeError(f"STU RegIII l={l}: cert_lb={cert_lb} < 0")
                    if cert_lb - raw > max_r3_viol:
                        max_r3_viol = cert_lb - raw
                    if abs(cert_uncomp - raw) > max_stu_gap:
                        max_stu_gap = abs(cert_uncomp - raw)
    if n_r1_pts == 0 or n_r2_pts == 0 or n_r3_pts == 0:
        raise RuntimeError(f"STU: zero evaluated samples (r1={n_r1_pts}, r2={n_r2_pts}, r3={n_r3_pts})")
    if max_r1_viol > 1e-11 or max_r3_viol > 1e-11 or max_stu_gap > 1e-6:
        raise RuntimeError(
            f"STU CROSS-CHECK FAIL! r1={max_r1_viol:.2e}, r3={max_r3_viol:.2e}, two_sided={max_stu_gap:.2e}"
        )
    print(
        f"  [OK] cert_stripped_scalar_stu.json: RegI={max_r1_viol:+.2e} ({n_r1_pts} pts, worst=l={worst_stu_r1[0]}/x={worst_stu_r1[1]:.6g}), "
        f"RegII min(raw/floor)={min_r2_ratio:.2f}x ({n_r2_pts} pts), "
        f"RegIII={max_r3_viol:+.2e} ({n_r3_pts} pts), two-sided |A_int+eps-raw|={max_stu_gap:.2e} (v-sub verified)"
    )
    print("\nALL 6 REGIONS I-III QUADRATURE CROSS-CHECKS SUCCEEDED.")


if __name__ == "__main__":
    main()
