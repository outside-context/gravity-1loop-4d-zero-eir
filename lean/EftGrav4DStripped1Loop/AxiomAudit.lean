import Lean
import EftGrav4DStripped1Loop.Kernel
import EftGrav4DStripped1Loop.AlgebraicTools
import EftGrav4DStripped1Loop.AnalyticCore4D
import EftGrav4DStripped1Loop.AnalyticCoreEM4D
import EftGrav4DStripped1Loop.AnalyticCoreSTU
import EftGrav4DStripped1Loop.StrippedScalarFixedT
import EftGrav4DStripped1Loop.StrippedPhoton1Loop
import EftGrav4DStripped1Loop.StrippedGrav4h1Loop
import EftGrav4DStripped1Loop.StrippedScalarSTU

/-!
# EftGrav4DStripped1Loop.AxiomAudit — Unified Build-Time Transitive Axiom Gate

Audits EVERY headline theorem AND EVERY public declaration in `EftGrav4DStripped1Loop.*`
via `Lean.collectAxioms`, asserting strictly standard Lean foundational axioms
`[propext, Classical.choice, Quot.sound]`: 0 `sorryAx`, 0 `Lean.ofReduceBool` (`native_decide`), 0 custom axioms.
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Name := [
    `EftGrav4DStripped1Loop.checkScaledBernstein1D_sound,
    `EftGrav4DStripped1Loop.checkScaledBernstein2D_sound,
    `EftGrav4DStripped1Loop.wallis_even_lt_four_thirds_all,
    `EftGrav4DStripped1Loop.beta0_rem1_universal_lt_bounds,
    `EftGrav4DStripped1Loop.beta4_bump_C4_exact_ok,
    `EftGrav4DStripped1Loop.beta8_bump_C8_exact_ok,
    `EftGrav4DStripped1Loop.three_region_zero_eir_covers_all_spins,
    `EftGrav4DStripped1Loop.three_region_zero_eir_with_lII_covers_all_spins,
    `EftGrav4DStripped1Loop.stu_tau_ge_x_div3_num_int,
    `EftGrav4DStripped1Loop.stu_tau_cubic_identity_int,
    `EftGrav4DStripped1Loop.sonin_polya_small_angle_const_lt_one,
    `EftGrav4DStripped1Loop.sonin_polya_turning_floor_exact,
    `EftGrav4DStripped1Loop.sonin_polya_v1_const_lt_sq,
    `EftGrav4DStripped1Loop.sonin_polya_wallis_num_lt_all,
    `EftGrav4DStripped1Loop.stu_hypergeom_quadratic_step_exact,
    `EftGrav4DStripped1Loop.zero_eir_bound_of_dispersion,
    `EftGrav4DStripped1Loop.frsSc_moments_and_bc_exact,
    `EftGrav4DStripped1Loop.frsSc_reg1_beta0_all_ok,
    `EftGrav4DStripped1Loop.frsSc_reg1_spin_coverage,
    `EftGrav4DStripped1Loop.frsSc_reg2_exact_gates_ok,
    `EftGrav4DStripped1Loop.frsSc_reg3_beta0_tiles_domain,
    `EftGrav4DStripped1Loop.frsSc_reg3_beta0_all_ok,
    `EftGrav4DStripped1Loop.frsSc_exact_zero_eir_bound,
    `EftGrav4DStripped1Loop.frsPh_moments_and_bc_exact,
    `EftGrav4DStripped1Loop.frsPh_reg1_beta0_all_ok,
    `EftGrav4DStripped1Loop.frsPh_reg1_beta4_all_ok,
    `EftGrav4DStripped1Loop.frsPh_reg1_spin_coverage,
    `EftGrav4DStripped1Loop.frsPh_reg2_exact_gates_ok,
    `EftGrav4DStripped1Loop.frsPh_reg3_beta0_tiles_domain,
    `EftGrav4DStripped1Loop.frsPh_reg3_beta0_all_ok,
    `EftGrav4DStripped1Loop.frsPh_reg3_beta4_tiles_domain,
    `EftGrav4DStripped1Loop.frsPh_reg3_beta4_all_ok,
    `EftGrav4DStripped1Loop.frsPh_exact_zero_eir_bound,
    `EftGrav4DStripped1Loop.frsGr_moments_and_bc_exact,
    `EftGrav4DStripped1Loop.frsGr_reg1_beta0_all_ok,
    `EftGrav4DStripped1Loop.frsGr_reg1_beta8_all_ok,
    `EftGrav4DStripped1Loop.frsGr_reg1_spin_coverage,
    `EftGrav4DStripped1Loop.frsGr_reg2_exact_gates_ok,
    `EftGrav4DStripped1Loop.frsGr_reg3_beta0_tiles_domain,
    `EftGrav4DStripped1Loop.frsGr_reg3_beta0_all_ok,
    `EftGrav4DStripped1Loop.frsGr_reg3_beta8_tiles_domain,
    `EftGrav4DStripped1Loop.frsGr_reg3_beta8_all_ok,
    `EftGrav4DStripped1Loop.frsGr_exact_zero_eir_bound,
    `EftGrav4DStripped1Loop.scSTU_moments_and_bc_exact,
    `EftGrav4DStripped1Loop.scSTU_reg1_all_ok,
    `EftGrav4DStripped1Loop.scSTU_reg1_spin_coverage,
    `EftGrav4DStripped1Loop.scSTU_reg2_exact_gates_ok,
    `EftGrav4DStripped1Loop.scSTU_reg3_tiles_domain,
    `EftGrav4DStripped1Loop.scSTU_reg3_all_ok,
    `EftGrav4DStripped1Loop.swampland_stripped_scalar_stu_exact
  ]
  if targets.length != 50 then
    throwError s!"UNEXPECTED audited target count: {targets.length} != 50!"
  for n in targets do
    if !env.contains n then
      throwError s!"MISSING DECLARATION in AxiomAudit targets: {n}!"
    let axs := (← Lean.collectAxioms n).toList
    for ax in axs do
      if !(allowed.contains ax) then
        throwError s!"FORBIDDEN AXIOM {ax} in audited theorem {n}!"
  let mut count := 0
  for (n, _) in env.constants.map₁.toList do
    if n.getRoot == `EftGrav4DStripped1Loop && !n.isInternal then
      count := count + 1
      let axs := (← Lean.collectAxioms n).toList
      for ax in axs do
        if !(allowed.contains ax) then
          throwError s!"FORBIDDEN AXIOM {ax} in EftGrav4DStripped1Loop declaration {n}!"
  if count != 1096 then
    throwError s!"UNEXPECTED public declaration count: {count} != 1096!"
  IO.println s!"[AXIOM GATE PASSED] All {targets.length} audited theorems + ALL {count} EftGrav4DStripped1Loop.* declarations verified: 0 sorry, 0 native_decide, strictly standard axioms."
