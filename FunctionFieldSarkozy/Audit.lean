import FunctionFieldSarkozy
import Lean.Util.CollectAxioms

/-! Audit the complete import graph of the supplied project. We select
by module, including private declarations and lemmas outside the project's
namespaces. Explicit assumptions on a theorem appear in its type. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`FunctionFieldSarkozy]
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

#print axioms FunctionFieldSarkozy.Paper.theorem_1_lower_char_two
#print axioms FunctionFieldSarkozy.Correction.theorem_1_lower_odd
#print axioms FunctionFieldSarkozy.theorem_1_lower
#print axioms FunctionFieldSarkozy.theorem_1_upper_of_42
#print axioms FunctionFieldSarkozy.Paper.full_expansion
#print axioms FunctionFieldSarkozy.Paper.proposition_5_6
#print axioms FunctionFieldSarkozy.Paper.proposition_5_3
#print axioms FunctionFieldSarkozy.Paper.proposition_5_5
#print axioms FunctionFieldSarkozy.Paper.theorem_1_upper_of_estimates
#print axioms FunctionFieldSarkozy.Paper.lemma_3_6
#print axioms FunctionFieldSarkozy.Paper.theorem_1_upper_of_prime_and_coefficients
#print axioms FunctionFieldSarkozy.Paper.denominator_combined
#print axioms FunctionFieldSarkozy.Paper.lambdaCoefficient_eq
#print axioms FunctionFieldSarkozy.Paper.proposition_7_2
#print axioms FunctionFieldSarkozy.Paper.corollary_7_1
#print axioms FunctionFieldSarkozy.Paper.theorem_1_upper_of_hayes_and_coefficients
#print axioms FunctionFieldSarkozy.Paper.lemma_6_1
#print axioms FunctionFieldSarkozy.Paper.gcd_sum
#print axioms FunctionFieldSarkozy.Paper.Series.times_controlled
#print axioms FunctionFieldSarkozy.Paper.pair_coefficient_bound
#print axioms FunctionFieldSarkozy.Paper.triple_coefficient_bound
#print axioms FunctionFieldSarkozy.Paper.theorem_1_upper_of_hayes_and_tail
#print axioms FunctionFieldSarkozy.Paper.Tail.lemma_9_2
#print axioms FunctionFieldSarkozy.Paper.Tail.difference
#print axioms FunctionFieldSarkozy.Paper.Tail.lemma_9_1
#print axioms FunctionFieldSarkozy.Paper.Tail.corollary_9_1
#print axioms FunctionFieldSarkozy.Paper.proposition_9_1
#print axioms FunctionFieldSarkozy.Paper.theorem_1_upper_of_hayes
#print axioms FunctionFieldSarkozy.Paper.Hayes.corollary_3_2
#print axioms FunctionFieldSarkozy.Paper.Hayes.small_case
#print axioms FunctionFieldSarkozy.Paper.Hayes.decompose
#print axioms FunctionFieldSarkozy.Paper.Hayes.lemma_3_5
#print axioms FunctionFieldSarkozy.Paper.Hayes.principal
#print axioms FunctionFieldSarkozy.Paper.Hayes.theorem_F_of_pollack_and_weil
#print axioms FunctionFieldSarkozy.Paper.theorem_1_upper_of_pollack_and_weil
#print axioms FunctionFieldSarkozy.D_is_maximum
#print axioms FunctionFieldSarkozy.shiftedD_eq
#print axioms FunctionFieldSarkozy.theorem_1_lower_D
#print axioms FunctionFieldSarkozy.theorem_1_upper_D

open FunctionFieldSarkozy FunctionFieldSarkozy.Paper in
section
#check theorem_1_lower_D
#check theorem_1_upper_D
#check shiftedD_eq
#print Hayes.Pollack
#print Hayes.Weil22
end
#print axioms FunctionFieldSarkozy.Paper.Hayes.weil22_of_trace
#print axioms FunctionFieldSarkozy.Paper.Hayes.pollack_of_trace
#print axioms FunctionFieldSarkozy.theorem_1_upper_D_of_trace
#check FunctionFieldSarkozy.theorem_1_upper_D_of_trace
#print FunctionFieldSarkozy.Paper.Hayes.TraceFormula
#print axioms FunctionFieldSarkozy.Paper.Hayes.trace_of_inverse_roots
#print axioms FunctionFieldSarkozy.theorem_1_upper_D_of_inverse_roots
#check FunctionFieldSarkozy.theorem_1_upper_D_of_inverse_roots
#print FunctionFieldSarkozy.Paper.Hayes.InverseRootBound
#print axioms FunctionFieldSarkozy.Paper.Hayes.euler_product
#print axioms FunctionFieldSarkozy.Paper.Hayes.L_degree
#print axioms FunctionFieldSarkozy.Paper.Hayes.inverse_roots_of_grh
#print axioms FunctionFieldSarkozy.Paper.Hayes.pollack_of_grh
#print axioms FunctionFieldSarkozy.Paper.Hayes.weil22_of_grh
#print axioms FunctionFieldSarkozy.theorem_1_upper_D_of_grh
#check FunctionFieldSarkozy.theorem_1_upper_D_of_grh
#print FunctionFieldSarkozy.Paper.Hayes.GRH
#print FunctionFieldSarkozy.Paper.Hayes.L

#print axioms PaperLib.Polynomial.norm_inv_root_hayesLPoly_eq_one_or_sqrt
#print axioms FunctionFieldSarkozy.Paper.Hayes.grh
#print axioms FunctionFieldSarkozy.theorem_1
#print axioms FunctionFieldSarkozy.theorem_1_lower_D
#print axioms FunctionFieldSarkozy.theorem_1_upper_D_unconditional

#check FunctionFieldSarkozy.theorem_1
#check FunctionFieldSarkozy.theorem_1_lower_D
#check FunctionFieldSarkozy.theorem_1_upper_D_unconditional
