#!/usr/bin/env python3
"""
Generate reproducible vector figures (TZ=UTC) for:
  "Zero-E_IR All-Spin Certificates for One-Loop Infrared-Finite 4D Gravitational Positivity"
Reads directly from ../certs/*.json for every certified curve and constant,
alongside published literature baselines (Bellazzini et al., Chang-Parra-Martinez,
Fernandez-Ruhdorfer-Serra) and proved analytical eikonal floors (64, 4, 32/3).
"""
import json
import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.special import eval_jacobi, eval_legendre, j0

os.environ["TZ"] = "UTC"

PAPER_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(os.path.dirname(PAPER_DIR), "certs")
FIG_DIR = os.path.join(PAPER_DIR, "figs")
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.5,
    "legend.fontsize": 7.8,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "axes.linewidth": 0.8,
})


def load_gu(cert_name):
    with open(os.path.join(CERT_DIR, cert_name), "r", encoding="utf-8") as fh:
        d = json.load(fh)
    g_u = [c[0] / c[1] for c in d["g_u"]]
    return d, g_u


def eval_poly(coeffs, x):
    acc = np.zeros_like(x, dtype=float)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def make_fig1():
    d, g_u = load_gu("cert_stripped_scalar_stu.json")
    t256, w256 = np.polynomial.legendre.leggauss(256)
    u = 0.5 * (t256 + 1.0)
    w = 0.5 * w256
    wg = w * eval_poly(g_u, u)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.05), gridspec_kw={"width_ratios": [1.18, 1.0]})

    # Panel (a): (1 + b_eff^3) P_{l,0}(x) vs b_eff across representative spins + eikonal limit + Region II floor
    Bs = np.linspace(0.0, 140.0, 700)
    IB = np.array([float(np.sum(wg * 2.0 * j0(B * u))) for B in Bs])
    ax1.plot(Bs, (1.0 + Bs**3) * IB, color="#111111", lw=1.6, ls="--", label=r"Eikonal ($s\to\infty$)", zorder=5)

    spin_specs = [
        (2,   "#1f77b4", r"$\ell = 2$"),
        (10,  "#2ca02c", r"$\ell = 10$"),
        (52,  "#d62728", r"$\ell = 52$"),
        (120, "#9467bd", r"$\ell = 120$"),
        (400, "#ff7f0e", r"$\ell = 400$"),
    ]
    for l, col, lbl in spin_specs:
        b_max_l = min(140.0, (2 * l + 1) / math.sqrt(3.0))
        bs_l = np.linspace(0.0, b_max_l, 500)
        xs_l = np.minimum(1.0, 3.0 * (bs_l / (2 * l + 1)) ** 2)
        xu2 = xs_l[:, None] * (u[None, :] ** 2)
        z = np.sqrt(np.maximum(0.0, (1.0 - xu2) / (1.0 + xu2 / 3.0)))
        vals = ((2.0 + xu2) * eval_legendre(l, z)) @ wg
        ax1.plot(bs_l, (1.0 + bs_l**3) * vals, color=col, lw=1.25, label=lbl, alpha=0.92)

    b0 = d["b0"]
    c_II = d["reg2"]["c_II"][0] / d["reg2"]["c_II"][1]
    ax1.axvline(b0, color="#555555", ls=":", lw=1.0)
    ax1.hlines(c_II, b0, 140.0, colors="#0b6e4f", linestyles="-", lw=2.0, zorder=4)
    ax1.axvspan(b0, 140.0, color="#0b6e4f", alpha=0.07)
    ax1.text(
        124.5, 3.6, rf"Reg. II floor" + "\n" + rf"$c_{{\mathrm{{II}}}}={c_II:.2f}$ ($b_{{\mathrm{{eff}}}}\geq {b0}$)",
        ha="center", va="bottom", fontsize=6.4, color="#0b6e4f", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.16", facecolor="#f0faf5", edgecolor="#0b6e4f", lw=0.65, alpha=0.94),
    )
    ax1.axhline(0.0, color="black", lw=0.7)
    ax1.set_yscale("symlog", linthresh=0.5)
    ax1.set_xlim(0.0, 140.0)
    ax1.set_ylim(-0.08, 280.0)
    ax1.set_xlabel(r"Effective impact parameter $b_{\mathrm{eff}} = (2\ell+1)\sqrt{M^2/(3s)}$")
    ax1.set_ylabel(r"Rescaled partial wave $(1+b_{\mathrm{eff}}^3)\,P_{\ell,0}^{\psi_\phi}(s)$")
    ax1.set_title(r"(a) Certified zero-$E_{\mathrm{IR}}$ $stu$ scalar nonnegativity ($\forall\ell\in 2\mathbb{N},\,s\geq M^2$)")
    ax1.grid(True, ls=":", alpha=0.4)
    # Compact 3-column legend sits strictly in open lower-right whitespace (b_eff > 55, y < 1.2), clear of all dips
    ax1.legend(loc="lower right", frameon=True, framealpha=0.95, ncol=3, fontsize=7.0, columnspacing=0.8, handlelength=1.4, borderpad=0.35)

    # Panel (b): Dot plot of C_phi vs published baselines and the exact Manov/Rudin/KR floor 64
    c_cert = d["C_phi_exact"][0] / d["C_phi_exact"][1]
    labels = [
        "Bellazzini et al.\n(2512.13780v3, unopt.)",
        "This work (exact $\\mathbb{Q}$\n+ Lean 4 certs, $E_{\\mathrm{IR}}=0$)",
        "Chang–Parra-Martinez\n(2501.17949v2, $2\\times 32.4$, grid)",
        "Exact Manov/Rudin/KR\neikonal floor ($C_\\phi \\geq 64$)",
    ]
    vals = [65.7, c_cert, 64.8, 64.0]
    colors = ["#7f7f7f", "#0b6e4f", "#4c78a8", "#c0392b"]
    markers = ["s", "o", "D", "^"]
    y_pos = np.arange(len(labels))
    for yp, v, col, mk in zip(y_pos, vals, colors, markers):
        ax2.axhline(yp, color="#dddddd", ls=":", lw=0.9, zorder=1)
        ax2.scatter([v], [yp], color=col, marker=mk, s=76 if abs(v - c_cert) < 1e-6 else 58,
                    edgecolors="#111111", linewidths=0.7, zorder=5)
        txt = f"{v:.3f}" if abs(v - c_cert) < 1e-6 else (f"{v:.1f}" if v != 64.0 else "64 (exact)")
        ax2.text(v + 0.08, yp, txt, va="center", ha="left", fontsize=8.2,
                 fontweight="bold" if abs(v - c_cert) < 1e-6 or v == 64.0 else "normal",
                 color="#0b6e4f" if abs(v - c_cert) < 1e-6 else ("#c0392b" if v == 64.0 else "#222222"))
    ax2.axvline(64.0, color="#c0392b", ls="--", lw=1.2, alpha=0.85, zorder=2)
    ax2.axvspan(63.5, 64.0, color="#c0392b", alpha=0.07, zorder=1)
    ax2.annotate(
        "", xy=(c_cert, 1.0), xytext=(64.0, 1.0),
        arrowprops=dict(arrowstyle="<->", color="#0b6e4f", lw=1.1, shrinkA=2, shrinkB=5),
        zorder=4,
    )
    gap_pct = 100.0 * (c_cert / 64.0 - 1.0)
    ax2.annotate(
        rf"$+{gap_pct:.3f}\%$ above floor",
        xy=(64.68, 1.0), xytext=(64.68, 1.46),
        ha="center", va="center", fontsize=7.6, color="#0b6e4f", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#f0faf5", edgecolor="#0b6e4f", lw=0.7),
    )
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=8.0)
    ax2.invert_yaxis()
    ax2.set_xlim(63.5, 66.45)
    ax2.set_ylim(3.55, -0.55)
    ax2.set_xlabel(r"Scalar bound constant $C_\phi$ (dot plot on zoomed scale $[63.5, 66.45]$)", fontsize=8.4)
    ax2.set_title(r"(b) Certified $C_\phi$ vs. literature & exact analytical floor $64$")
    ax2.grid(True, axis="x", ls=":", alpha=0.45)

    fig.tight_layout(w_pad=2.0)
    out = os.path.join(FIG_DIR, "fig1_stu_scalar_positivity.pdf")
    fig.savefig(out, bbox_inches="tight", pad_inches=0.06, metadata={"Creator": "", "Producer": "", "CreationDate": None})
    plt.close(fig)
    print(f"Wrote {out}")


def make_fig2():
    # Panel (a): Exact zero-E_IR fixed-t zeta bounds vs 2603.15755 & proved Siegel-Turan / Manov floors
    sc_d, sc_g = load_gu("cert_stripped_scalar_fixedt.json")
    ph_d, ph_g = load_gu("cert_stripped_photon_1loop.json")
    gr_d, gr_g = load_gu("cert_stripped_grav4h_1loop.json")
    ph_i, _ = load_gu("cert_stripped_photon_1loop_imp.json")
    gr_i, _ = load_gu("cert_stripped_grav4h_1loop_imp.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.05), gridspec_kw={"width_ratios": [1.05, 1.13]})

    sectors = [
        "Scalar $c_2$\n(fixed-$t$)",
        "Photon $\\alpha_2$\n(fixed-$t$)",
        "Graviton $g_4$\n(fixed-$t$)",
        "Photon $\\alpha_2$\n($\\alpha_3$ elim.)",
        "Graviton $g_4$\n($g_3^2,g_5$ elim.)",
    ]
    frs_vals = [90.0, 70.0, 70.0, 70.0, 70.0]
    cert_vals = [
        sc_d["zeta_exact"][0] / sc_d["zeta_exact"][1],
        ph_d["zeta_exact"][0] / ph_d["zeta_exact"][1],
        gr_d["zeta_exact"][0] / gr_d["zeta_exact"][1],
        ph_i["zeta_exact"][0] / ph_i["zeta_exact"][1],
        gr_i["zeta_exact"][0] / gr_i["zeta_exact"][1],
    ]

    x = np.arange(len(sectors))
    w_bar = 0.34
    b1 = ax1.bar(x - w_bar / 2.0, frs_vals, width=w_bar, color="#b0b0b0", edgecolor="#333333", lw=0.6, label=r"FRS (2603.15755v2, unopt.)")
    b2 = ax1.bar(x + w_bar / 2.0, cert_vals, width=w_bar, color="#0b6e4f", edgecolor="#111111", lw=0.6, label=r"This work (exact $\mathbb{Q}$, $E_{\mathrm{IR}}=0$)")
    ax1.hlines(4.0, -0.45, 2.45, colors="#111111", linestyles="--", lw=1.5, label=r"Exact Siegel–Turán floor $\zeta=4$")
    ax1.hlines(32.0 / 3.0, 2.55, 4.45, colors="#c0392b", linestyles="-.", lw=1.6, label=r"Exact Manov/Rudin/KR floor $\zeta_{\mathrm{imp}}=32/3$")

    for bar, v in zip(b2, cert_vals):
        ax1.text(bar.get_x() + bar.get_width() / 2.0, v * 1.15, f"{v:.2f}", ha="center", va="bottom", fontsize=7.6, fontweight="bold", color="#0b6e4f")
    for bar, v in zip(b1, frs_vals):
        ax1.text(bar.get_x() + bar.get_width() / 2.0, v * 1.07, f"{int(v)}", ha="center", va="bottom", fontsize=7.4, color="#555555")

    ax1.set_yscale("log")
    ax1.set_ylim(2.2, 620.0)
    ax1.set_xticks(x)
    ax1.set_xticklabels(sectors, fontsize=7.8)
    ax1.set_ylabel(r"Positivity constant $\zeta = g'(0)/2$")
    ax1.set_title(r"(a) Fixed-$t$ stripped 1-loop 4D bounds vs. FRS & exact floors")
    ax1.grid(True, axis="y", ls=":", alpha=0.45)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.3)

    # Panel (b): Certified positive high-spin/moderate-b_eff profiles across helicities beta=0, 4, 8
    t256, w256 = np.polynomial.legendre.leggauss(256)
    u = 0.5 * (t256 + 1.0)
    w = 0.5 * w256

    specs = [
        ("Scalar $c_2$ ($\\beta=0, J=40$)", sc_g, 0, 3, 40, "#1f77b4"),
        ("Photon $\\alpha_2$ ($\\beta=4, J=40$)", ph_g, 2, 1, 40, "#ff7f0e"),
        ("Graviton $g_4$ ($\\beta=8, J=40$)", gr_g, 4, 1, 40, "#0b6e4f"),
    ]
    # Sample uniformly in sqrt(x) (i.e. uniformly in b_eff) so b_eff in [0, 2] is completely smooth!
    sqx = np.linspace(0.0, math.sqrt(0.1), 600)
    xs = sqx ** 2
    for lbl, g_u, h_ch, p_H, J, col in specs:
        beta = 2 * h_ch
        beff = (2 * J + 1) * sqx
        xu2 = xs[:, None] * (u[None, :] ** 2)
        wg = w * eval_poly(g_u, u)
        ker = eval_jacobi(J - h_ch, 0, beta, 1.0 - 2.0 * xu2) / ((1.0 - 0.5 * xu2) ** p_H)
        vals = ker @ wg
        ax2.plot(beff, (1.0 + beff**3) * vals, color=col, lw=1.45, label=lbl)

    ax2.axhline(10.0, color="#333333", ls="--", lw=1.0, label=r"Asymptotic tail $w_0 \approx 10$ ($b_{\mathrm{eff}}^3\Psi_J\to w_0$)")
    ax2.axhline(0.0, color="black", lw=0.7)
    ax2.set_xlim(0.0, 26.0)
    ax2.set_ylim(-0.6, 42.0)
    ax2.set_xlabel(r"Impact parameter $b_{\mathrm{eff}} = (2J+1)\sqrt{q^2/s}$ ($x=q^2/s \in [0, 0.1]$)")
    ax2.set_ylabel(r"Rescaled partial wave $(1+b_{\mathrm{eff}}^3)\,\Psi_J^{(h)}(x)$")
    ax2.set_title(r"(b) Fixed-$t$ positivity & onset of $b_{\mathrm{eff}}^{-3}$ decay ($J=40$)")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94)

    fig.tight_layout(w_pad=2.0)
    out = os.path.join(FIG_DIR, "fig2_sector_bounds_comparison.pdf")
    fig.savefig(out, bbox_inches="tight", pad_inches=0.06, metadata={"Creator": "", "Producer": "", "CreationDate": None})
    plt.close(fig)
    print(f"Wrote {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
