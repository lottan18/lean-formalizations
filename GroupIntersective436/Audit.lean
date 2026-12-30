import GroupIntersective
import GroupIntersective.Obstruction
import GroupIntersective.ExceptionalRepair
import Lean.Util.CollectAxioms

/-! Audit the complete import graph of the supplied project. We select
by module, including private declarations and lemmas outside the project's
namespaces. Explicit assumptions on a theorem appear in its type. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`GroupIntersective, `PaperLib.NumberTheory.Sieve]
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
        checked := checked + 1
        if info.isTheorem then checkedThms := checkedThms + 1
  if checkedThms == 0 then throwError "No project theorems found"
  logInfo m!"Passed. Audited {checked} declarations, including {checkedThms} theorem declarations, in {files.toList.length} modules with declarations."

open GroupIntersective
#print IsIntersective
#print Avoids
#print D
#print Theorem_1_1
#print DensityIncrement
#print Proposition_5_1
#print Scheme
#print Increment
#check proposition_4_1
#check lemma_5_2
#check theorem_1_1_of_proposition_5_1
#print axioms remark_4_2
#print axioms remark_4_4
#print axioms proposition_4_1
#print axioms lemma_5_2
#print axioms theorem_1_1_of_proposition_5_1
#print Theorem_B_i
#print Theorem_B_ii
#check lemma_4_3
#check lemma_6_2
#check lemma_6_3
#check lemma_7_1
#check proposition_7_2_zero
#check lemma_7_4
#print axioms lemma_4_3
#print axioms lemma_6_2
#print axioms lemma_6_3
#print axioms lemma_6_3_derivative
#print axioms lemma_7_1
#print axioms sharp_complete
#print axioms sharp_minimal
#print axioms proposition_7_2_zero
#print axioms lemma_7_4
#check equation_4_4
#check Extras.section_6_obstruction
#print axioms equation_4_4
#print axioms Extras.section_6_obstruction
#print Sieve.FundamentalLemma
#check lemma_6_4
#print axioms lemma_6_4
#check Sieve.equation_A_1
#print axioms Sieve.equation_A_1
#check Sieve.equation_A_3
#print axioms Sieve.equation_A_3
#check Sieve.equation_A_4
#print axioms Sieve.equation_A_4
#check Sieve.equation_A_2
#print axioms Sieve.equation_A_2
#check Sieve.proposition_7_2
#print axioms Sieve.proposition_7_2
#check equation_8_11
#print axioms equation_8_11
#check proposition_7_2_endpoint
#print axioms proposition_7_2_endpoint
#print Theorem_A
#print Lemma_5_4
#print Lemma_8_1
#check dvd_scale
#print axioms dvd_scale
#check scale_upper
#print axioms scale_upper
#check lemma_8_2
#print axioms lemma_8_2

#check equation_8_9
#print axioms equation_8_9
#check equation_8_10
#print axioms equation_8_10
#check equation_8_12
#print axioms equation_8_12
#check equation_8_13
#print axioms equation_8_13
#check equation_8_14
#print axioms equation_8_14
#check equation_8_15
#print axioms equation_8_15

#check J_le
#print axioms J_le
#check PositiveShape.leading_pos
#print axioms PositiveShape.leading_pos
#check endpoint_exists
#print axioms endpoint_exists
#check endpoint_bounds
#print axioms endpoint_bounds
#check large_partial
#print axioms large_partial
#check minor_factors
#print axioms minor_factors
#check phase_change
#print axioms phase_change
#check lemma_8_3
#print axioms lemma_8_3

#check weighted_parts
#print axioms weighted_parts
#check equation_9_4
#print axioms equation_9_4
#check equation_9_5
#print axioms equation_9_5
#check equation_9_6
#print axioms equation_9_6
#check equation_9_7
#print axioms equation_9_7
#print SectionSixBound
#print ExceptionalProduct
#print Lemma_9_1
#check equation_9_1
#print axioms equation_9_1
#check local_major_bound
#print axioms local_major_bound
#check lemma_9_1_printed
#print axioms lemma_9_1_printed
#check lemma_9_1_of_exceptional
#print axioms lemma_9_1_of_exceptional
#check Extras.exceptional_product
#print axioms Extras.exceptional_product
#check Extras.lemma_9_1
#print axioms Extras.lemma_9_1
#print MajorArc
#check equation_10_3
#print axioms equation_10_3
#check lemma_10_2
#print axioms lemma_10_2

#check equation_10_7
#print axioms equation_10_7
#check equation_10_8
#print axioms equation_10_8
#check equation_10_9
#print axioms equation_10_9
#check lemma_10_3
#print axioms lemma_10_3

#check orthogonality
#print axioms orthogonality
#check fourier_inversion
#print axioms fourier_inversion
#check parseval
#print axioms parseval
#check fourier_triple
#print axioms fourier_triple
#check equation_10_10
#print axioms equation_10_10
#check minor_mass
#print axioms minor_mass
#check equation_10_11
#print axioms equation_10_11
#check Narrow.disjoint
#print axioms Narrow.disjoint
#check Narrow.contains
#print axioms Narrow.contains
#check arc_parameters
#print axioms arc_parameters
#check local_arc_bound
#print axioms local_arc_bound
#check envelope_integral
#print axioms envelope_integral
#check central_integral
#print axioms central_integral
#check equation_10_14
#print axioms equation_10_14
#check central_gain
#print axioms central_gain
#print Lemma_10_1
#check equation_10_15
#print axioms equation_10_15
#check equation_10_16
#print axioms equation_10_16
#check weight_energy
#print axioms weight_energy
#check weight_energy_le
#print axioms weight_energy_le
#check replacement_loss
#print axioms replacement_loss
#check equation_10_17
#print axioms equation_10_17
#check weighted_frequency
#print axioms weighted_frequency
#check lemma_10_1
#print axioms lemma_10_1
#print ClassicalCase
#check fractions_card
#print axioms fractions_card
#check maximum_frequency
#print axioms maximum_frequency
#check equation_11_3
#print axioms equation_11_3
#check equation_11_4
#print axioms equation_11_4
#check equation_11_7
#print axioms equation_11_7
#check classical_progression
#print axioms classical_progression
#check absorb_power
#print axioms absorb_power
#check equation_11_1
#print axioms equation_11_1
#check classical_case
#print axioms classical_case
#print FourierInput
#print SparseGain
#check sparse_window
#print axioms sparse_window
#check equation_12_2
#print axioms equation_12_2
#check sparse_interval
#print axioms sparse_interval
#print SparseFourier
#check proposition_5_1_of_sparse
#print axioms proposition_5_1_of_sparse
#check theorem_1_1_of_sparse
#print axioms theorem_1_1_of_sparse

#check residue_orthogonal
#print axioms residue_orthogonal
#check fourier_fiber
#print axioms fourier_fiber
#check fourier_fiber_energy
#print axioms fourier_fiber_energy
#check block_induction
#print axioms block_induction
#check quiet_small
#print axioms quiet_small
#check quiet_l1
#print axioms quiet_l1
#check quiet_class
#print axioms quiet_class
#check no_gain
#print axioms no_gain
#check gain_single
#print axioms gain_single
#check gain_energy
#print axioms gain_energy
#check lemma_5_4
#print axioms lemma_5_4
#check theorem_1_1_of_sparse_inputs
#print axioms theorem_1_1_of_sparse_inputs

#check cube_uniform
#print axioms cube_uniform
#check equation_12_3
#print axioms equation_12_3
#check Sparse.split
#print axioms Sparse.split
#check Sparse.star_full
#print axioms Sparse.star_full
#check Sparse.coprime
#print axioms Sparse.coprime
#check Sparse.divide
#print axioms Sparse.divide
#check Sparse.coprime_moduli
#print axioms Sparse.coprime_moduli
#check Sparse.equation_12_6
#print axioms Sparse.equation_12_6
#check Sparse.modulated_hat
#print axioms Sparse.modulated_hat
#check Sparse.total_length_sq
#print axioms Sparse.total_length_sq

#check Sparse.family_pairwise
#print axioms Sparse.family_pairwise
#check Sparse.lifted_not_dvd
#print axioms Sparse.lifted_not_dvd
#check Sparse.crt_fraction
#print axioms Sparse.crt_fraction
#check Sparse.residue_permutation
#print axioms Sparse.residue_permutation
#check Sparse.encode_inj
#print axioms Sparse.encode_inj
#check Sparse.energy_crt
#print axioms Sparse.energy_crt
#check Sparse.equation_12_7
#print axioms Sparse.equation_12_7
#check Sparse.level_comparison
#print axioms Sparse.level_comparison

#check Sparse.fiber_refine
#print axioms Sparse.fiber_refine
#check Sparse.dense_gain
#print axioms Sparse.dense_gain
#check Sparse.dense_signal
#print axioms Sparse.dense_signal
#check Sparse.equation_12_4
#print axioms Sparse.equation_12_4
#check Sparse.common_modulus
#print axioms Sparse.common_modulus
#check Sparse.equation_12_10
#print axioms Sparse.equation_12_10
#check Sparse.remove_background
#print axioms Sparse.remove_background
#check Sparse.extract_cube
#print axioms Sparse.extract_cube
#check Sparse.extract_low
#print axioms Sparse.extract_low
#check Sparse.low_progression
#print axioms Sparse.low_progression
#check Sieve.fundamentalLemma
#print axioms Sieve.fundamentalLemma
#check lemma_8_1
#print axioms lemma_8_1
#check theorem_1_1_of_estimates
#print axioms theorem_1_1_of_estimates
#check Rice.lemma_8_2
#print axioms Rice.lemma_8_2
#check Rice.lemma_8_3
#print axioms Rice.lemma_8_3
#check Rice.theorem_B_i
#print axioms Rice.theorem_B_i
#check theorem_1_1_of_complete
#print axioms theorem_1_1_of_complete
#check Rice.theorem_1_1_of_weil
#print axioms Rice.theorem_1_1_of_weil
#check Rice.finiteFieldWeil
#print axioms Rice.finiteFieldWeil
#check theorem_B_i
#print axioms theorem_B_i
#check theorem_1_1
#print axioms theorem_1_1
#check theorem_A
#print axioms theorem_A
/-! Check the actual constants used by the proofs of Theorem 1.1. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut bodies : NameMap (Array Name) := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`GroupIntersective).isPrefixOf modName then
      for name in data.constNames, info in data.constants do
        let some value := info.value? (allowOpaque := true) | continue
        bodies := bodies.insert name value.getUsedConstants
  let required := #[``Rice.finiteFieldWeil, ``Rice.theorem_B_i, ``Rice.lemma_8_3, ``Extras.lemma_9_1,
    ``Extras.exceptional_product, ``Sieve.fundamentalLemma, ``lemma_7_4, ``lemma_8_1,
    ``ExponentialSum.norm_sum_addChar_poly_le_of_lt]
  let tests := #[(``theorem_1_1, required)]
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
    logInfo m!"Verified dependencies for {root} {required}"

