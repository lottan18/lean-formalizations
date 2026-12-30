import FunctionFieldBourgain
import Lean.Util.CollectAxioms

/-! Audit the complete import graph of the supplied project. We select
by module, including private declarations and lemmas outside the project's
namespaces. Explicit assumptions on a theorem appear in its type. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`FunctionFieldBourgain]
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


open FunctionFieldBourgain

/- Verify that the final proofs actually use the arithmetic and analytic steps. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut bodies : NameMap (Array Name) := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`FunctionFieldBourgain).isPrefixOf modName then
      for name in data.constNames, info in data.constants do
        let some value := info.value? (allowOpaque := true) | continue
        bodies := bodies.insert name value.getUsedConstants

  let moment := #[``EC.lemma_2_1, ``EC.lemma_4_3, ``EC.singular_bound, ``EC.regular_moment,
    ``EC.recurrence, ``EC.high_moment]
  let inverse := moment ++ #[``LLWProof.prime_count, ``LLWProof.kg_partition,
    ``LLWProof.approximate_moment, ``preliminary, ``short_scale_fixed, ``epsilonfree_fixed]
  let circle := inverse ++ #[``epsilonfree43, ``Supplement.repeat_complete, ``GaussSumBound,
    ``minorarcestimate, ``major_arc, ``outermajorreduction, ``Crosc, ``D_maximal, ``linear_maximal]
  let tests := #[
    (``Arxiv.theorem_2, circle ++ #[``transfer, ``normal_form, ``osc_maximal, ``osc_implies_ae,
      ``norm_convergence_of_ae, ``Arxiv.finiteOsc_le]),
    (``Arxiv.theorem_6, inverse ++ #[``Approx.reduced]),
    (``Arxiv.theorem_7, inverse),
    (``AtInfinity.theorem_6, inverse ++ #[``AtInfinity.reduced_coprime, ``AtInfinity.ord_accuracy]),
    (``AtInfinity.theorem_7, inverse ++ #[``AtInfinity.approx_pair]),
    (``AtInfinity.corollary_C_3, inverse ++ #[``Supplement.repeat_complete,
      ``AtInfinity.residue_fraction, ``Arxiv.height_frac])]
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
    if seen.contains ``LLWProof.mean_of_KLZ || seen.contains ``LLWProof.llw_of_mean_value then
      throwError "The proof of {root} uses the conditional route"
    logInfo m!"Verified proof dependencies for {root} {required}"

#print FunctionFieldBourgain.Arxiv.Bounds
#print FunctionFieldBourgain.Arxiv.finiteOsc
#print FunctionFieldBourgain.jointAverage
#print FunctionFieldBourgain.DiscreteTheorem
#print FunctionFieldBourgain.EpsilonFree
#check FunctionFieldBourgain.Arxiv.theorem_2
#print axioms FunctionFieldBourgain.Arxiv.theorem_2
#check FunctionFieldBourgain.Arxiv.theorem_3
#print axioms FunctionFieldBourgain.Arxiv.theorem_3
#check FunctionFieldBourgain.Arxiv.theorem_4
#print axioms FunctionFieldBourgain.Arxiv.theorem_4
#check FunctionFieldBourgain.Arxiv.theorem_5
#print axioms FunctionFieldBourgain.Arxiv.theorem_5
#check FunctionFieldBourgain.Arxiv.theorem_6
#print axioms FunctionFieldBourgain.Arxiv.theorem_6
#check FunctionFieldBourgain.Arxiv.theorem_7
#print axioms FunctionFieldBourgain.Arxiv.theorem_7
#check FunctionFieldBourgain.Arxiv.corollary_C_1
#print axioms FunctionFieldBourgain.Arxiv.corollary_C_1
#print FunctionFieldBourgain.AtInfinity.OrdLT
#print FunctionFieldBourgain.AtInfinity.Pair
#print FunctionFieldBourgain.AtInfinity.exponentialSum
#check FunctionFieldBourgain.Arxiv.proposition_B_1
#print axioms FunctionFieldBourgain.Arxiv.proposition_B_1
#check FunctionFieldBourgain.Arxiv.corollary_C_2
#print axioms FunctionFieldBourgain.Arxiv.corollary_C_2
#check FunctionFieldBourgain.Arxiv.corollary_C_3
#print axioms FunctionFieldBourgain.Arxiv.corollary_C_3
#check FunctionFieldBourgain.AtInfinity.theorem_6
#print axioms FunctionFieldBourgain.AtInfinity.theorem_6
#check FunctionFieldBourgain.AtInfinity.theorem_7
#print axioms FunctionFieldBourgain.AtInfinity.theorem_7
#check FunctionFieldBourgain.AtInfinity.proposition_B_1
#print axioms FunctionFieldBourgain.AtInfinity.proposition_B_1
#check FunctionFieldBourgain.AtInfinity.corollary_C_1
#print axioms FunctionFieldBourgain.AtInfinity.corollary_C_1
#check FunctionFieldBourgain.AtInfinity.corollary_C_2
#print axioms FunctionFieldBourgain.AtInfinity.corollary_C_2
#check FunctionFieldBourgain.AtInfinity.corollary_C_3
#print axioms FunctionFieldBourgain.AtInfinity.corollary_C_3
#check FunctionFieldBourgain.AtInfinity.trivial_estimate
#print axioms FunctionFieldBourgain.AtInfinity.trivial_estimate
#check FunctionFieldBourgain.Unconditional.theorem_1_2
#print axioms FunctionFieldBourgain.Unconditional.theorem_1_2
#check FunctionFieldBourgain.Unconditional.number_theory
#print axioms FunctionFieldBourgain.Unconditional.number_theory
#check FunctionFieldBourgain.preliminary
#print axioms FunctionFieldBourgain.preliminary
#check FunctionFieldBourgain.EC.recurrence
#print axioms FunctionFieldBourgain.EC.recurrence
#check FunctionFieldBourgain.EC.high_moment
#print axioms FunctionFieldBourgain.EC.high_moment
#check FunctionFieldBourgain.Approx.reduced
#print axioms FunctionFieldBourgain.Approx.reduced
#print FunctionFieldBourgain.LLW
#print FunctionFieldBourgain.GaussWithLinear
#print FunctionFieldBourgain.PaperTheorem
#print FunctionFieldBourgain.Conclusions
#check FunctionFieldBourgain.theorem_1_2
#print axioms FunctionFieldBourgain.theorem_1_2
#check FunctionFieldBourgain.theorem_4_2
#print axioms FunctionFieldBourgain.theorem_4_2
#check FunctionFieldBourgain.theorem_5_6
#print axioms FunctionFieldBourgain.theorem_5_6
#check FunctionFieldBourgain.discrete_printed
#print axioms FunctionFieldBourgain.discrete_printed
#check FunctionFieldBourgain.epsilonfree31
#print axioms FunctionFieldBourgain.epsilonfree31
#check FunctionFieldBourgain.epsilonfree43
#print axioms FunctionFieldBourgain.epsilonfree43
#check FunctionFieldBourgain.smallbeta_inverse
#print axioms FunctionFieldBourgain.smallbeta_inverse
#check FunctionFieldBourgain.minorarcestimate
#print axioms FunctionFieldBourgain.minorarcestimate
#check FunctionFieldBourgain.major_arc
#print axioms FunctionFieldBourgain.major_arc
#check FunctionFieldBourgain.Crosc
#print axioms FunctionFieldBourgain.Crosc
#check FunctionFieldBourgain.D_maximal
#print axioms FunctionFieldBourgain.D_maximal
#check FunctionFieldBourgain.linear_maximal
#print axioms FunctionFieldBourgain.linear_maximal
#check FunctionFieldBourgain.GaussSumBound
#print axioms FunctionFieldBourgain.GaussSumBound
#check FunctionFieldBourgain.Supplement.discrete_from_LLW
#print axioms FunctionFieldBourgain.Supplement.discrete_from_LLW
#check FunctionFieldBourgain.Supplement.theorem_1_2
#print axioms FunctionFieldBourgain.Supplement.theorem_1_2
#print FunctionFieldBourgain.LLWProof.MeanValue
#check FunctionFieldBourgain.LLWProof.prime_count
#print axioms FunctionFieldBourgain.LLWProof.prime_count
#check FunctionFieldBourgain.LLWProof.kg_partition
#print axioms FunctionFieldBourgain.LLWProof.kg_partition
#check FunctionFieldBourgain.LLWProof.llw_of_mean_value
#print axioms FunctionFieldBourgain.LLWProof.llw_of_mean_value
#check FunctionFieldBourgain.theorem_1_2_of_mean_value
#print axioms FunctionFieldBourgain.theorem_1_2_of_mean_value
#check FunctionFieldBourgain.Supplement.discrete_from_mean_value
#print axioms FunctionFieldBourgain.Supplement.discrete_from_mean_value
#check FunctionFieldBourgain.Supplement.theorem_1_2_of_mean_value
#print axioms FunctionFieldBourgain.Supplement.theorem_1_2_of_mean_value
#print FunctionFieldBourgain.LLWProof.KLZ
#print FunctionFieldBourgain.LLWProof.closedExponents
#print FunctionFieldBourgain.LLWProof.independentExponents
#print FunctionFieldBourgain.LLWProof.pairCount
#check FunctionFieldBourgain.LLWProof.mean_of_KLZ
#print axioms FunctionFieldBourgain.LLWProof.mean_of_KLZ
#check FunctionFieldBourgain.LLWProof.llw_of_KLZ
#print axioms FunctionFieldBourgain.LLWProof.llw_of_KLZ
#check FunctionFieldBourgain.theorem_1_2_of_KLZ
#print axioms FunctionFieldBourgain.theorem_1_2_of_KLZ
#check FunctionFieldBourgain.Supplement.discrete_from_KLZ
#print axioms FunctionFieldBourgain.Supplement.discrete_from_KLZ
#check FunctionFieldBourgain.Supplement.theorem_1_2_of_KLZ
#print axioms FunctionFieldBourgain.Supplement.theorem_1_2_of_KLZ
#check FunctionFieldBourgain.EC.field_bound
#print axioms FunctionFieldBourgain.EC.field_bound
#check FunctionFieldBourgain.EC.square_bound
#print axioms FunctionFieldBourgain.EC.square_bound
#check FunctionFieldBourgain.EC.independent_closed
#print axioms FunctionFieldBourgain.EC.independent_closed
#check FunctionFieldBourgain.EC.lemma_4_3
#print axioms FunctionFieldBourgain.EC.lemma_4_3
#check FunctionFieldBourgain.EC.lemma_3_2
#print axioms FunctionFieldBourgain.EC.lemma_3_2
#check FunctionFieldBourgain.EC.lemma_2_1
#print axioms FunctionFieldBourgain.EC.lemma_2_1
#check FunctionFieldBourgain.EC.lemma_2_1_axis
#print axioms FunctionFieldBourgain.EC.lemma_2_1_axis
#check FunctionFieldBourgain.EC.singular_case
#print axioms FunctionFieldBourgain.EC.singular_case
