import LottTheorems
import Lean.Util.CollectAxioms

/-! Collect transitive axiom dependencies by source module. This includes
private and generated declarations and all imported vendored modules. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`LottTheorems, `SimplexDensity, `PaperLib, `OAI]
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (fun n => n.isPrefixOf modName) then
      modules := modules + 1
      for name in data.constNames, info in data.constants do
        let unexpected := (← collectAxioms name).filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "Unexpected axiom dependencies in {name} from {modName}: {unexpected}"
        checked := checked + 1
        if info.isTheorem then theorems := theorems + 1
  unless modules == 294 do throwError "Expected 294 local modules, found {modules}."
  if theorems == 0 then throwError "No project theorems found."
  logInfo m!"Passed the audit of {checked} declarations ({theorems} theorems) from {modules} local modules."

open LottTheorems.Simplex
#print axioms theorem_1_1
#print axioms corollary_1_2
#print axioms corollary_1_3
#print axioms density_threshold
#print axioms hasSimilarCopy_iff_isometry
#print axioms direct_two_height
#print axioms direct_matrix_count
#print axioms targetCount_transfer
#print axioms gram_euler_lower
#print axioms modularNumerator_decay
#print axioms weighted_major_moment
#print axioms hasRealChart
#print axioms nearCounts_of_chart
#print axioms mixedArcBounds_of_matrix
#print axioms kitaokaLowerBound
#print axioms simplex_count
#print axioms nearCounts_general
#print axioms powerSaving_paper
#print axioms manuscript_with_citations
#print axioms manuscript_of_kim
#print axioms kim_two_step_radial
#print axioms kim_unfold
#print axioms kim_quotient_height
#print axioms kim_angular_factor
#print axioms Kim.compact_parabolic_formula
#print axioms Kim.compact_slices
#print axioms Kim.decomposition
#print axioms Kim.flags_parabolic
#print axioms Kim.upper_mul
#print axioms Kim.shear_mul
#print axioms Kim.volume_unipotentCell
#print axioms Kim.unipotent_shear_preserving
#print axioms Kim.parabolicMeasure_haar
#print axioms Kim.measurable_sectionOf
#print axioms Kim.base_span
#print axioms Kim.rank_lift
#print axioms Kim.parabolic_transversal
#print axioms Kim.lift_height
#print axioms Kim.fibreEquiv
#print axioms Kim.both_orders
#print axioms Kim.reduction_quotient

/-! Check the actual constants used by the proofs of the four public results. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut bodies : NameMap (Array Name) := {}
  let mut alternate : NameSet := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`LottTheorems).isPrefixOf modName || (`SimplexDensity).isPrefixOf modName then
      for name in data.constNames, info in data.constants do
        if modName.toString.startsWith "LottTheorems.Simplex.Direct" then
          alternate := alternate.insert name
        let some value := info.value? (allowOpaque := true) | continue
        bodies := bodies.insert name value.getUsedConstants
  let required := #[``kim_balanced_matrix_bound, ``Kim.flag_integral, ``Kim.lattice_mean,
    ``Kim.line_mean, ``Kim.rank_mean_step, ``Kim.both_orders, ``Kim.exists_domain,
    ``Kim.LowerEquation.flag_mean, ``Kim.UpperEquation.inside_mean, ``kitaokaLowerBound]
  let tests := #[(``theorem_1_1, required), (``corollary_1_2, required),
    (``corollary_1_3, required.push ``grid_identity), (``density_threshold, required)]
  for (root, required) in tests do
    let mut seen : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let name := todo.back!
      todo := todo.pop
      if seen.contains name then continue
      seen := seen.insert name
      if alternate.contains name then throwError "Unexpected direct count {name} in {root}"
      if let some deps := bodies.find? name then
        todo := todo ++ deps
    for n in required do
      unless seen.contains n do throwError "Missing proof dependency {n} in {root}"
    logInfo m!"Verified dependencies for {root} {required}"

#print axioms Kim.exists_domain
#print axioms Kim.line_mean
#print axioms Kim.rank_mean_step
#print axioms Kim.lattice_mean
#print axioms Kim.flag_integral
#print axioms Kim.model_nonempty
