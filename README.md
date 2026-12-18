# Zero-$`E_{\mathrm{IR}}`$ All-Spin Certificates for One-Loop 4D Gravitational Positivity

[![Paper PDF](https://img.shields.io/badge/Paper-PDF-b31b1b)](paper/main.pdf)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean/lean-toolchain)
[![Exact Verifier](https://img.shields.io/badge/Verifier-stdlib--only%20exact%20Q-0b6e4f)](verify.py)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

> **TL;DR:** Unconditional all-spin, continuous-mass exact-rational kernel-positivity certificates (zero excluded tail, $`E_{\mathrm{IR}} \equiv 0`$) for Weinberg-stripped one-loop 4D gravitational dispersion relations across scalars, photons, and four-gravitons.
>
> Includes a sharp single-functional eikonal floor ($`C_\phi \ge 64`$, $`\zeta_{\mathrm{imp}} \ge 32/3`$), a leading-region asymptotic diagnosis corroborated at $`80`$-digit precision and by a 2D physical-cutoff smeared-arc check (`scripts/audit_bellazzini_c3.py`) of `2512.13780v3` Eqs. (C.3)/(C.4)/(C.11), and a standalone Lean 4 algebraic witness-checking library for the four primary sectors.

![Certified zero-E_IR stu scalar partial waves and comparison against literature and exact analytical floor 64](assets/overview.png)

## Headline Results

Every decimal entry below displays an exact rational kernel-positivity certificate proved over **all** admissible spins and **all** continuous masses with zero excluded tail ($`E_{\mathrm{IR}} \equiv 0`$). Physical EFT inequalities are strictly conditional on regulated-first detector-scaling-limit hypotheses (H1)–(H4).

Ratios in `Lit./Cert.` compare leading gravitational coefficients against published benchmarks (not full EFT inequalities including higher-derivative or mixed-loop remainders). The two $`u^2`$-eliminated fixed-$`t`$ sectors (`R06`, `R07`) are exact-Python-only.

| Sector | Exact Rational Constant | Decimal | Literature | Exact Eikonal Floor | Lit./Cert. \| Cert./Floor | Verification |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| 4D $`stu`$ Scalar $`\hat{c}_{2,0}`$ (tree $`\hat{c}_{3,1}`$ elim.) | $`C_\phi = \frac{10{,}651{,}644}{163{,}001}`$ | 65.3471 | 65.7 (`2512.13780v3`, unopt.)<br>64.8 (`2501.17949v2`†, grid) | 64 (Manov/Rudin/KR/GM; single-func.) | 1.005× (0.84% > 64.8) \| **1.021×** | `verify.py` + Lean 4 witnesses |
| 4D Fixed-$`t`$ Scalar $`c_2`$ ($`x_{\max} \le \frac{1}{10}`$) | $`\zeta_\phi = \frac{1{,}005{,}487}{185{,}624}`$ | 5.4168 | ~90 (`2603.15755v2`, unopt.) | 4 (Siegel–Turán) | 16.6× \| 1.354× | `verify.py` + Lean 4 witnesses |
| 4D Fixed-$`t`$ Photon $`\alpha_2`$ ($`x_{\max} \le \frac{1}{10}`$) | $`\zeta_\gamma = \frac{137{,}317}{25{,}126}`$ | 5.4651 | ~70 (`2603.15755v2`, unopt.) | 4 (Siegel–Turán) | 12.8× \| 1.366× | `verify.py` + Lean 4 witnesses |
| 4D Fixed-$`t`$ Graviton $`g_4`$ ($`x_{\max} \le \frac{1}{10}`$) | $`\zeta_h = \frac{947{,}455}{169{,}194}`$ | 5.5998 | ~70 (`2603.15755v2`\*, unopt.) | 4 (Siegel–Turán) | 12.5× \| 1.400× | `verify.py` + Lean 4 witnesses |
| 4D Photon $`\alpha_2`$ (tree $`\alpha_3`$ elim.) | $`\zeta_\gamma^{\mathrm{imp}} = \frac{2{,}068{,}593}{145{,}214}`$ | 14.2451 | ~70 (`2603.15755v2`, unopt.) | $`\frac{32}{3} \approx 10.667`$ | 4.9× \| 1.335× | `verify.py` (exact $`\mathbb{Q}`$ only) |
| 4D Graviton $`g_4`$ (tree $`g_3^2, g_5`$ elim.) | $`\zeta_h^{\mathrm{imp}} = \frac{1{,}925{,}497}{133{,}022}`$ | 14.4750 | ~70 (`2603.15755v2`\*, unopt.) | $`\frac{32}{3} \approx 10.667`$ | 4.8× \| 1.357× | `verify.py` (exact $`\mathbb{Q}`$ only) |

*†Chang–Parra-Martinez (`2501.17949v2`) report an uncertified finite-grid bound $`2 \times 32.4 = 64.8`$ using a 20D functional space with null constraints (and an all-orders eikonal-resummed finite 4D bound $`g_2 \ge -259/M^4`$ in Eq. (5.19)); our certified single-functional $`65.3471`$ is $`0.84\%`$ looser.*
*\*Applies to the dimensionally consistent stripped four-graviton bound correcting `2603.15755v2` Eq. (F.10) via Eq. (F.7).*

## Quick Start

```bash
# 1. Verify cryptographic checksums (<1 s)
sha256sum -c SHA256SUMS.txt

# 2. Run stdlib-only exact-rational verifier (~2 min; zero floating-point decision gates)
python3 -B -O verify.py

# 3. Run 64-case adversarial corruption suite (~6-8 min; rejects all fault injections)
python3 -B -O test_verify_negative.py

# 4. (Optional, requires numpy/scipy; ~6 s) Run 256-node Gauss-Legendre cross-check
python3 -B -O cross_check_quadrature.py

# 5. (Optional, requires mpmath; ~60 s) Reproduce 80-digit Remark 3.3, 2D R(L)->1 & Eq. (C.4)/(C.11) audit
python3 -B scripts/audit_bellazzini_c3.py

# 6. (Optional, requires Lean v4.36.0; ~45-60 min sequential, or ~15-20 min bounded-parallel;
#     ~8 GB RAM/shard for the 15 `decide`-heavy STU Region I shards)
cd lean && \
  for i in $(seq 0 14); do lake build EftGrav4DStripped1Loop.StrippedScalarSTUReg1_$i; done && \
  for m in StrippedScalarSTUReg3 StrippedScalarSTU StrippedScalarFixedT StrippedPhoton1Loop StrippedGrav4h1Loop AxiomAudit; do \
    lake build EftGrav4DStripped1Loop.$m; \
  done && \
  lake build
```

## Key Analytical Findings

- **Sharp Eikonal Floor & Strict All-Spin Gap (Proposition 3.4):** Combining Rudin's $`C^\infty`$ half-ball factorization with the weighted Turán operator of Manov (2024, Remark 2) and Gorbachev–Manov (2026) ($`\rho(x) = 1 - 3|x|^2`$ on $`B_{1/2}`$, top eigenvalue $`3\pi/32`$) proves $`\zeta_{\mathrm{imp}} \ge 32/3`$ and $`C_\phi \ge 64`$ within the single-functional, $`u^2`$-eliminated class:

```math
64 \;\le\; C_{\phi,\mathrm{optimal}} \;\le\; \frac{10{,}651{,}644}{163{,}001} \;\approx\; 65.3471083
\qquad (\text{single-functional, } u^2\text{-eliminated class})
```

  Our all-spin scalar certificate lies within **2.105%** of the exact eikonal floor. Equality in the relaxed eikonal problem is attained by the rotationally averaged autocorrelation of $`f(x) = 2 - 8|x|^2 + \frac{8}{\sqrt{3}} x_1`$, which violates finite-spin positivity in numerical 2D quadrature ($`P_{30,0}^{\psi_{\mathrm{ext}}}(17/200) \approx -2.8756\times 10^{-4} < 0`$).
  By $`SO(2)`$-orthogonality and Young's inequality (Section 3.3), conditioned on that sign the true all-spin optimum lies strictly above $`64`$.

- **Leading-Region Factor-of-2 Diagnosis & Mixed-Loop Audit (Remark 3.3 & Corollary 3.2):** Euler-inversion asymptotics corroborated at $`80`$-digit precision and by a 2D physical-cutoff ($`|w| = M^6/(M^2+q^2)`$) smeared-arc check (`scripts/audit_bellazzini_c3.py`, giving $`R(L) = 0.6386, 0.8082, 0.9013, 0.9500 \to 1`$ at $`L = 10, 20, 40, 80`$) indicate that small-$`q`$ dilogarithmic box terms in `2512.13780v3` Eq. (C.3) supply $`\kappa_{\mathrm{1\text{-}loop}} = 1/(4\pi^2)`$.
  This matches `2501.17949v2` Eq. (5.15) and `2603.15755v2` Eq. (F.3) at leading-log order:

```math
\hat{c}_{2,0} M^4 \;\ge\; -C_\phi \left[8\pi G_{\mathcal{E}} - \kappa_{\mathrm{1\text{-}loop}} (8\pi G_{\mathcal{E}})^2\right] + O(G_{\mathcal{E}}\hat{c}_{n,k} M^{2n}) + O(G_{\mathcal{E}}^3) + O(G M^2)
```

  Under $`\hat{c}_{n,k} M^{2n} \ll G_{\mathcal{E}}`$ the leading inequality is asymptotically automatic, whereas at saturation $`\hat{c}_{2,0} M^4 = O(G_{\mathcal{E}})`$ the **leading** $`O(G_{\mathcal{E}})`$ inequality is genuinely nontrivial while mixed loops enter at $`O(G_{\mathcal{E}}^2)`$ (tree-level $`\hat{c}_{3,1}`$ elimination does not cancel its mixed soft-log loop, which gives $`\approx -0.01728`$ for $`g_{\mathrm{stu}}`$).
  Direct contour integration of `2512.13780v3` Eq. (C.4) around $`|w| = M^6/(M^2+q^2)`$ gives $`+4 + 2(q^2/M^2)\log(1+M^2/q^2)`$ (smearing to $`+4.110515`$), opposite in sign to printed Eq. (C.11) ($`-4.110515`$, which also lacks an $`M^2`$ dimensional prefactor).

- **Sonin–Pólya Envelope & Denominator-Free Compactification (Section 2):** Gives an elementary proof of $`(1-z^2)^{3/4}|P_{2m}'(z)| < \sqrt{2m + 1/2}`$ (weaker globally than AKS10's $`0.825031\sqrt{2m+2/3}`$) together with the restricted-domain tightening $`\frac{41}{50}\sqrt{2m+1/2}`$ on $`b_{\mathrm{II}} \ge 20`$ (nonempty for $`m \ge 7`$, where it improves on AKS10 and raises $`\delta_{\mathrm{II}}`$ from $`0.0527`$ to $`0.0573`$).
  The diffeomorphism $`v = u\sqrt{(1+y)/(1+yu^2)}`$ removes denominator poles from the $`stu`$ Legendre argument, avoiding $`e^{b_0}`$ amplification in the Region III denominator/weight truncation remainder.

## Repository Layout

| Path | Description |
| --- | --- |
| `paper/main.pdf`, `paper/main.tex` | Standalone 25-page preprint (deterministic UTC build, 0 warnings, 0 overfull/underfull hboxes) |
| `paper/generate_figs.py`, `paper/figs/` | Reproducible vector figure generator and PDFs (`fig1`, `fig2`) |
| `assets/overview.png` | 150-DPI hero preview rendered from `paper/figs/fig1_stu_scalar_positivity.pdf` |
| `certs/*.json` | All 6 float-free exact-rational JSON certificates (zero $`E_{\mathrm{IR}}`$; byte-identical to `v7`/`v8`) |
| `verify.py` | Zero-dependency Python 3 exact-rational verifier (polynomial reconstruction, interval bounds, Manov floor, pinned 27-file Lean literal/interface sync) |
| `test_verify_negative.py` | 64-case targeted adversarial fault-injection suite (including stored `reg2` field tampers and multiline Lean interface injections) |
| `cross_check_quadrature.py` | Independent 256-node Gauss–Legendre quadrature cross-check across Regions I–III |
| `scripts/audit_bellazzini_c3.py` | Optional 80-digit `mpmath` audit reproducing Remark 3.3's Eq. (C.3) table, 2D physical-cutoff $`R(L) \to 1`$ convergence, and Eq. (C.4) vs. Eq. (C.11) mixed-loop audit |
| `lean/` | Standalone zero-dependency Lean `v4.36.0` witness-checking library `EftGrav4DStripped1Loop` (28 files, 8,198 LOC = 3,138 shared Part I core + 5,060 Part II witness data/modules; 50 audited headline theorems, 1,096 public declarations; byte-identical to `v7`/`v8`) |
| `THEOREM_MAP.json` | Machine-readable mapping from paper theorems to Lean declarations, JSON certs, and verifier entrypoints |
| `BUILD_RECEIPT.log` | Frozen Lean `v4.36.0` 58/58 build + `AxiomAudit` receipt (byte-identical `lean/`) together with fresh `v9` runs of `verify.py`, `test_verify_negative.py`, `cross_check_quadrature.py`, `scripts/audit_bellazzini_c3.py`, and `pdflatex` |
| `MANIFEST.json`, `SHA256SUMS.txt` | Archive inventory and cryptographic SHA-256 digests |

## Candid Trust Boundary

We separate verification into three explicit layers:

1. **Lean `v4.36.0` algebraic witness-checking library (`EftGrav4DStripped1Loop`):** Checks—with 0 `sorry`, 0 `native_decide`, and strictly `[propext, Classical.choice, Quot.sound]`—the reusable `OrderedCommRing` 1D/2D Bernstein soundness proofs, Wallis/Rodrigues/Sonin–Pólya arithmetic lemmas, three-region coverage, and (for sectors `R02`–`R05`) exported guarded moments, Region I/III Bernstein witnesses + tilings, and Region II gates.
   - Also includes 3-line conditional ring-rearrangement wrappers taking `heavy_nonneg` as an opaque interface field.
   - *Not formalized in Lean:* polynomial reconstruction from $`g(u)`$, STU $`\Phi_m`$ Chebyshev enclosures, Region II interval arithmetic, classical ODE/Sturm–Liouville calculus, Lebesgue spectral integration, or the two $`u^2`$-eliminated sectors (`R06`, `R07`, exact-Python-only).
   - Note that the frozen doc-comment on `gravLoop` in `StrippedScalarSTU.lean` predates Corollary 3.2's explicit mixed-remainder bookkeeping (the abstract ring lemma itself is unaffected).
2. **Exact-rational Python verifier (`verify.py`):** Uses exact integer/`Fraction` arithmetic for all certificate decisions (floats only for display) to independently reconstruct every polynomial, STU $`\Phi_m`$ enclosure ($`\max_m \varepsilon_m = \frac{1}{22{,}642{,}560{,}606}`$), Region II interval/bivariate-Bernstein bound (validating `beta`, `max_slice`, `tot_c`, `delta_II`, `c_II`), Region III 2D matrix, and Manov floor algebra across all 6 certificates.
   - Performs exact synchronization of selected exported literal data, pins the 27-file Lean package inventory (including `AxiomAudit.lean`), and runs whitespace-normalized structural checks on the 4 Lean compositional interfaces and headline theorems, backed by 64/64 rejected fault injections in `test_verify_negative.py`.
3. **Classical analysis & physics hypotheses (paper):** Section 2, Section 3.3, and self-contained Appendix A supply the Sturm–Liouville double-IBP, Sonin–Pólya ODE, Rudin–Manov, and continuum-to-Bernstein bridges; Corollaries 3.2 and 4.2 remain strictly conditional on regulated-first detector-scaling-limit hypotheses (H1)–(H4).

## Citation

```bibtex
@misc{whetstone2026zeroeir,
  author       = {Whetstone Math},
  title        = {Zero-$E_{\mathrm{IR}}$ All-Spin Certificates for One-Loop Infrared-Finite Four-Dimensional Gravitational Positivity},
  year         = {2026},
  month        = {December},
  note         = {Archive \texttt{gravity-1loop-4d-zero-eir-v9}; companion to \url{https://github.com/outside-context/gravity-swampland-4d}}
}
```

## Authorship and AI Assistance

Analytical derivations, exact-rational certificate search, the standalone Lean 4 library (`EftGrav4DStripped1Loop`), the Python 3 verification suite (`verify.py`), and manuscript drafting were produced primarily via AI-assisted mathematical research workflows under human direction and oversight.

Independent line-by-line human verification of every analytic step has not been performed; all mathematical claims rest solely on the explicit proofs in `paper/main.pdf` and the independently reproducible Lean 4 and exact-rational certificates in this archive.

## License

Released under the [MIT License](LICENSE).
