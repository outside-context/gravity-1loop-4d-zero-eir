import EftGrav4DStripped1Loop.StrippedScalarSTUBase
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_0
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_1
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_2
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_3
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_4
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_5
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_6
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_7
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_8
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_9
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_10
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_11
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_12
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_13
import EftGrav4DStripped1Loop.StrippedScalarSTUReg1_14
import EftGrav4DStripped1Loop.StrippedScalarSTUReg3

/-!
# EftGrav4DStripped1Loop.StrippedScalarSTU — Zero-E_IR 1-Loop 4D `stu`-Symmetric Scalar Positivity

Exact-rational 3-region all-spin, continuous-mass nonnegativity certificate (ZERO `E_IR`)
for Bellazzini et al. (`arXiv:2512.13780` Sec. 7 & App. A.2):
  `C_φ = 10651644/163001 ≈ 65.347108 < 65.7`,
  exact `c_{3,1}` elimination (`∫_0^1 u² g(u) du = 0`), `ℓ_0 = 580`, `b_0 = 109`, `E_IR = 0`.
Lean verifies the exact rational moments/boundary conditions, Region II tail gates,
Region III domain tiling, and exported integer-scaled 1D/2D Bernstein nonnegativity certificates
(`≥ 0`, eliminating the inter-grid dips of naive finite-grid prototypes such as
`min P = -6.51e-6` at `ℓ=52, s≈13`) with zero `E_IR`.
The compositional interface `StrippedScalarSTUCompositionalInterface` formalizes the
ring-level dispersion rearrangement conditional on `2512.13780` Sec. 4.2 (Eq. (4.10))
functional unitarity and Sec. 5 (Eq. (5.10)) vanishing mismatch integral (with ZERO `E_IR` field).
-/

namespace EftGrav4DStripped1Loop

theorem scSTU_reg1_all_ok : (scSTUReg1_s0_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s0_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s0_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s0_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s0_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s1_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s1_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s1_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s1_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s1_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s2_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s2_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s2_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s2_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s2_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s3_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s3_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s3_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s3_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s3_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s4_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s4_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s4_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s4_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s4_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s5_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s5_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s5_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s5_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s5_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s6_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s6_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s6_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s6_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s6_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s7_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s7_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s7_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s7_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s7_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s8_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s8_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s8_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s8_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s8_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s9_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s9_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s9_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s9_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s9_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s10_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s10_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s10_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s10_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s10_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s11_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s11_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s11_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s11_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s11_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s12_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s12_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s12_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s12_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s12_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s13_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s13_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s13_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s13_b3.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s13_b4.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) ∧ (scSTUReg1_s14_b0.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s14_b1.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true ∧ scSTUReg1_s14_b2.all (fun p => scSTUCheckSpinCert p.1 p.2.1 p.2.2) = true) :=
  ⟨scSTU_reg1_shard0_ok, scSTU_reg1_shard1_ok, scSTU_reg1_shard2_ok, scSTU_reg1_shard3_ok, scSTU_reg1_shard4_ok, scSTU_reg1_shard5_ok, scSTU_reg1_shard6_ok, scSTU_reg1_shard7_ok, scSTU_reg1_shard8_ok, scSTU_reg1_shard9_ok, scSTU_reg1_shard10_ok, scSTU_reg1_shard11_ok, scSTU_reg1_shard12_ok, scSTU_reg1_shard13_ok, scSTU_reg1_shard14_ok⟩

private def checkBatchEvenSpins (cur : Nat) : List (Nat × Q × List scSTUIntCert) → Option Nat
  | [] => some cur
  | p :: rest => if p.1 == cur then checkBatchEvenSpins (cur + 2) rest else none

private def checkAllEvenBatches (cur : Nat) : List (List (Nat × Q × List scSTUIntCert)) → Nat
  | [] => cur
  | b :: bs =>
    match checkBatchEvenSpins cur b with
    | some nxt => checkAllEvenBatches nxt bs
    | none => 0

/-- Exact Region I spin-set coverage across all 15 shards (73 batches):
verifies that the certified spin labels equal `[0, 2, ..., scSTUL0 - 2]` (`290` even spins)
in exact strictly increasing order with zero gaps and zero duplicates.
Note: the intermediate `Phi_m` Chebyshev enclosures (`up_intervals`/`lo_intervals`) are verified
in exact rational arithmetic by `verify.py`; Lean checks the 4,681 final `P_x` 1D Bernstein intervals. -/
theorem scSTU_reg1_spin_coverage :
    (checkAllEvenBatches 0 [
      scSTUReg1_s0_b0, scSTUReg1_s0_b1, scSTUReg1_s0_b2, scSTUReg1_s0_b3, scSTUReg1_s0_b4,
      scSTUReg1_s1_b0, scSTUReg1_s1_b1, scSTUReg1_s1_b2, scSTUReg1_s1_b3, scSTUReg1_s1_b4,
      scSTUReg1_s2_b0, scSTUReg1_s2_b1, scSTUReg1_s2_b2, scSTUReg1_s2_b3, scSTUReg1_s2_b4,
      scSTUReg1_s3_b0, scSTUReg1_s3_b1, scSTUReg1_s3_b2, scSTUReg1_s3_b3, scSTUReg1_s3_b4,
      scSTUReg1_s4_b0, scSTUReg1_s4_b1, scSTUReg1_s4_b2, scSTUReg1_s4_b3, scSTUReg1_s4_b4,
      scSTUReg1_s5_b0, scSTUReg1_s5_b1, scSTUReg1_s5_b2, scSTUReg1_s5_b3, scSTUReg1_s5_b4,
      scSTUReg1_s6_b0, scSTUReg1_s6_b1, scSTUReg1_s6_b2, scSTUReg1_s6_b3, scSTUReg1_s6_b4,
      scSTUReg1_s7_b0, scSTUReg1_s7_b1, scSTUReg1_s7_b2, scSTUReg1_s7_b3, scSTUReg1_s7_b4,
      scSTUReg1_s8_b0, scSTUReg1_s8_b1, scSTUReg1_s8_b2, scSTUReg1_s8_b3, scSTUReg1_s8_b4,
      scSTUReg1_s9_b0, scSTUReg1_s9_b1, scSTUReg1_s9_b2, scSTUReg1_s9_b3, scSTUReg1_s9_b4,
      scSTUReg1_s10_b0, scSTUReg1_s10_b1, scSTUReg1_s10_b2, scSTUReg1_s10_b3, scSTUReg1_s10_b4,
      scSTUReg1_s11_b0, scSTUReg1_s11_b1, scSTUReg1_s11_b2, scSTUReg1_s11_b3, scSTUReg1_s11_b4,
      scSTUReg1_s12_b0, scSTUReg1_s12_b1, scSTUReg1_s12_b2, scSTUReg1_s12_b3, scSTUReg1_s12_b4,
      scSTUReg1_s13_b0, scSTUReg1_s13_b1, scSTUReg1_s13_b2, scSTUReg1_s13_b3, scSTUReg1_s13_b4,
      scSTUReg1_s14_b0, scSTUReg1_s14_b1, scSTUReg1_s14_b2] == scSTUL0) = true := by
  decide

/-! ## Conditional Compositional Theorem Interface (`arXiv:2512.13780v3` Sec. 3.2, Sec. 4.2, Sec. 5, Sec. 7, & App. A.2/C)
ZERO `E_IR` field. Explicitly conditioned on Bellazzini et al.'s detector-scaling-limit hypotheses:
  (H1) Sec. 3.2 & Sec. 4.2 (Eqs. (1.1), (4.10)): Existence of IR-finite stripped amplitude `M_E` in the detector
       scaling limit, where the finite `O(G)` Bessel arc at infinity vanishes as `G, E → 0` with `G_E` fixed;
  (H2)-(H3) Sec. 4.2 (Eqs. (4.8), (4.12)) & Sec. 5 (Eq. (5.10)): Regulated-first positivity of the smeared hard
       spectral sum (at fixed `E > 0`, small `G`), bounded soft mismatch on `q ∈ [0, E)`, and scaling limit
       taken on nonnegative quantities (no blanket interchange inside the forward-singular `1/t` integrand);
  (H4) Sec. 7 & App. C: Normalized IR-to-UV dispersion identity in the perturbative `G_E` and weak-Wilson-coefficient
       hierarchy `ĉ_{n,k} M^{2n} ≪ G_E` (where `gravLoop = 8π G_E - κ_{1-loop} (8π G_E)² + O(G_E³) + O(G M²)`;
       full `2512.13780v3` Eq. (C.3) small-`q` boxes yield `κ_{1-loop} = 1/(4π²)`, reconciling `2501.17949v2`
       Eq. (5.15) and `2603.15755v2` Eq. (F.3), vs. `1/(2π²)` printed in `2512.13780v3` Eq. (7.5)). -/
structure StrippedScalarSTUCompositionalInterface (R : Type) [OCR : OrderedCommRing R] where
  c20M4 : R      -- dimensionless Wilson coefficient `ĉ_{2,0} M⁴` (exact `c_{3,1}` eliminated)
  gravLoop : R   -- `8π G_E - κ_{1-loop} (8π G_E)² + O(G_E³) + O(G M²)` leading small-`G_E` IR-finite term (under `ĉ_{n,k} M^{2n} ≪ G_E`)
  heavySum : R   -- UV spectral integral over ALL even `ℓ ≥ 0`, ALL `s ≥ M²`, ALL `b_eff ∈ (0, ∞)` (ZERO `E_IR`)
  heavy_nonneg : OCR.le OCR.zero heavySum
  dispersion_ineq :
    OCR.le heavySum
           (OCR.add (OCR.mul (ofNatR (R := R) scSTUCPhiExact.den) c20M4)
                    (OCR.mul (ofNatR (R := R) scSTUCPhiExact.num.toNat) gravLoop))

theorem swampland_stripped_scalar_stu_exact {R : Type} [OCR : OrderedCommRing R]
    (I : StrippedScalarSTUCompositionalInterface R) :
    OCR.le (OCR.neg (OCR.mul (ofNatR (R := R) scSTUCPhiExact.num.toNat) I.gravLoop))
           (OCR.mul (ofNatR (R := R) scSTUCPhiExact.den) I.c20M4) :=
  zero_eir_bound_of_dispersion I.heavy_nonneg I.dispersion_ineq

end EftGrav4DStripped1Loop
