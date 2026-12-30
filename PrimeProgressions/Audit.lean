import Maynard
import Progressions
import Progressions.Obstruction
import Lean.Util.CollectAxioms

/-! Audit the complete import graph of the supplied project. We select
by module, including private declarations and lemmas outside the project's
namespaces. Explicit assumptions on a theorem appear in its type. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let localRoots : Array Name := #[`Progressions, `Maynard]
  let roots := localRoots ++ #[`PrimeGapsTheory, `PrimeGapsCert, `PrimeNumberTheoremAnd,
    `Robin1984, `Architect, `BombieriVinogradov, `Solution]
  let mut localFiles : NameSet := {}
  let mut localThms : Nat := 0
  let mut localDecls : Nat := 0
  let mut checked : Nat := 0
  let mut checkedThms : Nat := 0
  let mut files : NameSet := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (fun n => n.isPrefixOf modName) then
      for name in data.constNames, info in data.constants do
        files := files.insert modName
        let unexpected := (← collectAxioms name).filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "Unexpected axiom dependencies in {name} ({modName}) {unexpected}"
        if localRoots.any (fun n => n.isPrefixOf modName) then
          localFiles := localFiles.insert modName
          localDecls := localDecls + 1
          if info.isTheorem then localThms := localThms + 1
        checked := checked + 1
        if info.isTheorem then checkedThms := checkedThms + 1
  if localThms == 0 then throwError "No project theorems found"
  logInfo m!"Passed. Audited {localDecls} project declarations, including {localThms} theorems in {localFiles.toList.length} modules with declarations."
  logInfo m!"Including bundled dependencies, audited {checked} declarations, including {checkedThms} theorem declarations, in {files.toList.length} modules with declarations."

/- A checked lemma can still be unused. Trace the proof terms of the final
statements back to the named steps of the argument. Stop at dependencies
outside these two libraries, except to record the names that they supply. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut bodies : NameMap (Array Name) := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`Progressions).isPrefixOf modName || (`Maynard).isPrefixOf modName then
      for name in data.constNames, info in data.constants do
        let some value := info.value? (allowOpaque := true) | continue
        bodies := bodies.insert name value.getUsedConstants
  let shared := #[``Progressions.PET.paper_schedule_and_checked, ``Progressions.Divisor.shrink,
    ``Progressions.BoundedSplit.combine, ``Progressions.PSZ.polynomial_grid,
    ``Progressions.BadPrime.good_average_dyadic]
  let tests := #[
    (``Progressions.Lattice.theorem_1, shared ++ #[``Progressions.Lattice.equation_2_1,
      ``PNT.primeCounting, ``Progressions.Lattice.von_neumann]),
    (``Progressions.Twins.generalized_twins, shared ++ #[``Progressions.Twins.theorem_B,
      ``BombieriVinogradov.bombieriVinogradov]),
    (``Progressions.Twins.gap_246, shared ++ #[``Progressions.Twins.fifty,
      ``PrimeGaps.existsEpsCert50, ``BombieriVinogradov.bombieriVinogradov])]
  for (root, required) in tests do
    let mut seen : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let name := todo.back!
      todo := todo.pop
      if seen.contains name then continue
      seen := seen.insert name
      if let some deps := bodies.find? name then
        todo := todo ++ deps
    for n in required do
      unless seen.contains n do throwError "Missing proof dependency {n} in {root}"
    logInfo m!"Verified proof dependencies for {root} {required}"

#print Progressions.generalPosition
#print Progressions.inBox
#check Progressions.Lattice.equation_2_1
#print axioms Progressions.Lattice.equation_2_1

#print Progressions.latticeTheorem
#print Progressions.Twins.twinTheorem
#print Progressions.Twins.GapConclusion
#print Progressions.GridInput
#print Progressions.BoxInput
#print Progressions.AtScale
#check Progressions.Lattice.theorem_1
#check Progressions.Twins.theorem_1
#check Progressions.Twins.gap
#print axioms Progressions.Lattice.theorem_1
#print axioms Progressions.Twins.theorem_1
#print axioms Progressions.Twins.gap
#print axioms Progressions.Twins.corollary_1_1
#print axioms Progressions.Model.theorem_D
#print axioms Progressions.Dual.tolerances
#print axioms Progressions.GCS.gcs_equiv
#print axioms Progressions.recurrence_of_grid
#print axioms Progressions.w_trick
#print axioms Progressions.dominated
#print axioms Progressions.small_steps
#print Progressions.cubeTests
#print axioms Progressions.Dual.proposition_4_1
#print axioms Progressions.moment_conditions
#check Progressions.models_of_forms
#print axioms Progressions.models_of_forms
#print Progressions.Diagnostic.TooLarge
#check Progressions.Diagnostic.fixed_scale_obstruction
#print axioms Progressions.Diagnostic.fixed_scale_obstruction
#print Progressions.Repair.Concatenation
#check Progressions.Repair.proposition_4_1
#print axioms Progressions.Repair.proposition_4_1
#print axioms Progressions.Dual.short_shift
#print axioms Progressions.Dual.mixed_proposition_4_1
#print axioms Progressions.Repair.approximation
#print Progressions.Repair.Input
#print Progressions.Repair.atCutoff
#check Progressions.Repair.theorem_1
#print axioms Progressions.Repair.theorem_1
#print axioms Progressions.PET.start
#print axioms Progressions.PET.System.double_step
#print axioms Progressions.PET.System.terminal
#print Progressions.Reference.KKL
#print Progressions.Reference.PETBound
#print Progressions.Reference.Rectangles
#print Progressions.Reference.A1
#print Progressions.Reference.twinForms
#print axioms Progressions.Reference.History.invariant
#print axioms Progressions.Reference.Produced.eligible
#print axioms Progressions.Reference.Eligible.select
#print axioms Progressions.Reference.combine
#print axioms Progressions.Forms.subproduct_eq_scalar
#print axioms Progressions.Twins.TwinForms.bad_pair_iff
#print axioms Progressions.Twins.TwinForms.uniform_of_interval_forms
#check Progressions.Reference.lattice
#print axioms Progressions.Reference.lattice
#check Progressions.Reference.twins
#print axioms Progressions.Reference.twins
#check Progressions.Reference.fixed_shifts
#print axioms Progressions.Reference.fixed_shifts
#check Progressions.Reference.gap
#print axioms Progressions.Reference.gap
#print Progressions.Dual.VonNeumann
#check Progressions.PET.van_der_corput
#print axioms Progressions.PET.van_der_corput
#check Progressions.Terminal.weighted_von_neumann
#print axioms Progressions.Terminal.weighted_von_neumann
#print axioms Progressions.Terminal.estimate
#print axioms Progressions.Terminal.active_missing
#print axioms Progressions.Terminal.moved_eq
#check Progressions.Terminal.original_bound
#print axioms Progressions.Terminal.original_bound
#print axioms Progressions.Divisor.moments
#print axioms Progressions.Divisor.correlation
#check Progressions.Divisor.arbitrary_shifts
#print axioms Progressions.Divisor.arbitrary_shifts
#check Progressions.Divisor.shrink
#print axioms Progressions.Divisor.shrink
#print Progressions.PET.Schedule
#print axioms Progressions.PET.Invariant.common
#print axioms Progressions.PET.descent
#check Progressions.PET.schedule_of_family
#print axioms Progressions.PET.schedule_of_family
#print axioms Progressions.PET.Separated.step
#print axioms Progressions.PET.distinct_slopes
#check Progressions.PET.lemma_3_2_and_descent
#print axioms Progressions.PET.lemma_3_2_and_descent
#print axioms Progressions.Alignment.eligible
#print axioms Progressions.Alignment.compute
#check Progressions.Alignment.no_short_common_multiple
#print axioms Progressions.Alignment.no_short_common_multiple
#print axioms Progressions.PET.UniqueAt.step
#print axioms Progressions.PET.unique_start
#print axioms Progressions.PET.Based.step
#check Progressions.PET.UniqueAt.varies
#print axioms Progressions.PET.UniqueAt.varies
#check Progressions.PET.paper_schedule_and_checked
#print axioms Progressions.PET.paper_schedule_and_checked
#check Progressions.BoundedSplit.split_power_frozen
#print axioms Progressions.BoundedSplit.split_power_frozen
#check Progressions.BoundedSplit.split_interval
#print axioms Progressions.BoundedSplit.split_interval
#check Progressions.PSZ.Color.vdW
#print axioms Progressions.PSZ.Color.vdW
#check Progressions.PSZ.Mix.weak_returns
#print axioms Progressions.PSZ.Mix.weak_returns
#check Progressions.PSZ.compact_returns
#print axioms Progressions.PSZ.compact_returns
#check Progressions.PSZ.System.maximal_szp
#print axioms Progressions.PSZ.System.maximal_szp
#check Progressions.PSZ.maximal_obstruction
#print axioms Progressions.PSZ.maximal_obstruction
#check Progressions.PSZ.Mix.Rel.relative_pet
#print axioms Progressions.PSZ.Mix.Rel.relative_pet
#check Progressions.PSZ.Relative.Fibres.sz_normalize
#print axioms Progressions.PSZ.Relative.Fibres.sz_normalize
#check Progressions.PSZ.uniform_count_of_symbolic
#print axioms Progressions.PSZ.uniform_count_of_symbolic
#check Progressions.PSZ.Relative.Fibres.Cuts.templates
#print axioms Progressions.PSZ.Relative.Fibres.Cuts.templates
#check Progressions.PSZ.Mix.Rel.conditional_events
#print axioms Progressions.PSZ.Mix.Rel.conditional_events
#check Progressions.PSZ.Mix.Rel.joint_witness
#print axioms Progressions.PSZ.Mix.Rel.joint_witness
#check Progressions.PSZ.System.larger_compact
#print axioms Progressions.PSZ.System.larger_compact
#check Progressions.PSZ.System.primitive
#print axioms Progressions.PSZ.System.primitive
#check Progressions.PSZ.System.extend
#print axioms Progressions.PSZ.System.extend
#check Progressions.PSZ.System.recurrence
#print axioms Progressions.PSZ.System.recurrence
#check Progressions.PSZ.symbolic
#print axioms Progressions.PSZ.symbolic
#check Progressions.PSZ.polynomial_grid
#print axioms Progressions.PSZ.polynomial_grid
#check Progressions.theorem_E
#print axioms Progressions.theorem_E
#check Progressions.BoundedSplit.affine_eliminate
#print axioms Progressions.BoundedSplit.affine_eliminate
#check Progressions.BoundedSplit.affine_bound
#print axioms Progressions.BoundedSplit.affine_bound
#check Progressions.PSZ.polynomial_szemeredi
#print axioms Progressions.PSZ.polynomial_szemeredi
#check Progressions.BoundedSplit.narrow
#print axioms Progressions.BoundedSplit.narrow
#check Progressions.BoundedSplit.combine
#print axioms Progressions.BoundedSplit.combine
#check Progressions.Lattice.of_forms_and_pet
#print axioms Progressions.Lattice.of_forms_and_pet
#check Progressions.Reference.Produced.admissible
#print axioms Progressions.Reference.Produced.admissible
#check Progressions.Reference.form_pad
#print axioms Progressions.Reference.form_pad
#check Progressions.Reference.all_roots
#print axioms Progressions.Reference.all_roots
#check Progressions.Reference.pet_of_moments
#print axioms Progressions.Reference.pet_of_moments
#check Progressions.PET.root_bound
#print axioms Progressions.PET.root_bound
#check Progressions.PET.boundary_majorant
#print axioms Progressions.PET.boundary_majorant
#check Progressions.Terminal.Forms.list_varies
#print axioms Progressions.Terminal.Forms.list_varies
#check Progressions.Terminal.Forms.moment_eq
#print axioms Progressions.Terminal.Forms.moment_eq
#check Progressions.Terminal.Forms.faces_eq
#print axioms Progressions.Terminal.Forms.faces_eq
#check Progressions.Terminal.Forms.fixed_varies
#print axioms Progressions.Terminal.Forms.fixed_varies
#check Progressions.Rect.finiteTests
#print axioms Progressions.Rect.finiteTests
#check Progressions.BoxForms.mixed
#print axioms Progressions.BoxForms.mixed
#check Progressions.BoxForms.grouped
#print axioms Progressions.BoxForms.grouped
#check Progressions.Rect.Estimate.boxes
#print axioms Progressions.Rect.Estimate.boxes
#check Progressions.Rect.Estimate.pet
#print axioms Progressions.Rect.Estimate.pet
#check Progressions.Lattice.of_forms
#print axioms Progressions.Lattice.of_forms
#check Progressions.BadPrime.proposition_2_1_moment
#print axioms Progressions.BadPrime.proposition_2_1_moment

/- Final sieve estimates and the unconditional lattice theorem. -/
#check Progressions.Selberg.cutoff
#print axioms Progressions.Selberg.cutoff
#check Progressions.Selberg.normalize
#print axioms Progressions.Selberg.normalize
#check Progressions.Selberg.inversion
#print axioms Progressions.Selberg.inversion
#check Progressions.Selberg.limiting_integral
#print axioms Progressions.Selberg.limiting_integral
#check Progressions.Selberg.main_eq_integral
#print axioms Progressions.Selberg.main_eq_integral
#check Progressions.Selberg.windowCore_limit
#print axioms Progressions.Selberg.windowCore_limit
#check Progressions.Selberg.windowCore_bound
#print axioms Progressions.Selberg.windowCore_bound
#check Progressions.Selberg.scalar_estimate
#print axioms Progressions.Selberg.scalar_estimate
#check Progressions.Selberg.eventually_cyclic_error
#print axioms Progressions.Selberg.eventually_cyclic_error
#check Progressions.Selberg.polynomial_forms
#print axioms Progressions.Selberg.polynomial_forms
#check Progressions.Lattice.von_neumann
#print axioms Progressions.Lattice.von_neumann
#check Progressions.Lattice.boxes
#print axioms Progressions.Lattice.boxes
#check Progressions.Lattice.theorem_1
#print axioms Progressions.Lattice.theorem_1
#check Progressions.BadPrime.good_average_dyadic
#print axioms Progressions.BadPrime.good_average_dyadic
#check Progressions.Selberg.tuple_forms
#print axioms Progressions.Selberg.tuple_forms
#check Progressions.Twins.rough_progressions
#print axioms Progressions.Twins.rough_progressions
#check Progressions.Twins.box_estimates
#print axioms Progressions.Twins.box_estimates
#check Progressions.Twins.polynomial_progressions
#print axioms Progressions.Twins.polynomial_progressions
#check Progressions.Twins.fixed_primes
#print axioms Progressions.Twins.fixed_primes
#check Progressions.Twins.gap_from_count
#print axioms Progressions.Twins.gap_from_count
#check Progressions.Twins.engelsma50_admissible
#print axioms Progressions.Twins.engelsma50_admissible
#check Progressions.Twins.engelsma50_diameter
#print axioms Progressions.Twins.engelsma50_diameter
#check Progressions.Twins.Slice.slice_identity
#print axioms Progressions.Twins.Slice.slice_identity
#check Progressions.Twins.count_of_normalized
#print axioms Progressions.Twins.count_of_normalized
#check Progressions.Twins.exists_residue_loss
#print axioms Progressions.Twins.exists_residue_loss
/- Generalized twins and the prime count in Theorem B. -/
#print Progressions.Twins.Count
#print Progressions.Twins.ambient
#print Progressions.Twins.Relative
#print Progressions.Twins.DenseConclusion
#print Progressions.Twins.Conclusions
#print Progressions.Twins.ShiftConclusion
#print Progressions.Twins.GapConclusion
#check BombieriVinogradov.bombieriVinogradov
#print axioms BombieriVinogradov.bombieriVinogradov
#check PrimeGaps.existsEpsCert50
#print axioms PrimeGaps.existsEpsCert50
#check Progressions.Twins.Slice.per_prime
#print axioms Progressions.Twins.Slice.per_prime
#check Progressions.Twins.maynard_first_upper
#print axioms Progressions.Twins.maynard_first_upper
#check Progressions.Twins.small_loss
#print axioms Progressions.Twins.small_loss
#check Progressions.Twins.cap_on_rough
#print axioms Progressions.Twins.cap_on_rough
#check Progressions.Twins.count_of_margin
#print axioms Progressions.Twins.count_of_margin
#check Progressions.Twins.large_M
#print axioms Progressions.Twins.large_M
#check Progressions.Twins.margin50
#print axioms Progressions.Twins.margin50
#check Progressions.Twins.theorem_B
#print axioms Progressions.Twins.theorem_B
#check Progressions.Twins.generalized_twins
#print axioms Progressions.Twins.generalized_twins
#check Progressions.Twins.fifty
#print axioms Progressions.Twins.fifty
#check Progressions.Twins.engelsma_progressions
#print axioms Progressions.Twins.engelsma_progressions
#check Progressions.Twins.gap_246
#print axioms Progressions.Twins.gap_246
