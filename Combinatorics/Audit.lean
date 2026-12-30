import Early
import Lean.Util.CollectAxioms

/-! Audit the complete import graph of the supplied project. We select
by module, including private declarations and lemmas outside the project's
namespaces. Explicit assumptions on a theorem appear in its type. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`Early]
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

#print axioms Early.Lattice.theorem_1_5
#print axioms Early.Differences.theorem_1_2
#print axioms Early.Differences.theorem_1_3
#print axioms Early.Differences.theorem_2_1_signed
#print axioms Early.Differences.theorem_3_2
#print axioms Early.Differences.strict_3_2
#print axioms Early.Differences.first_exception
#print axioms Early.Ramsey.theorem_1_3
#print axioms Early.Ramsey.theorem_3_4
#print axioms Early.Ramsey.theorem_3_7
#print axioms Early.Ramsey.theorem_3_8
#print axioms Early.Ramsey.theorem_7_1
#print axioms Early.Ramsey.corollary_7_2
#print axioms Early.Cover.proposition_1_2
#print axioms Early.Cover.proposition_3_2
#print axioms Early.Cover.proposition_3_1
#print axioms Early.Cover.corollary_2_10
#print axioms Early.Cover.extra9_member
#print axioms Early.Cover.Table.table_1
#print axioms Early.Cover.Table.table_9
#print axioms Early.Cover.Table.table_10
#print axioms Early.Cover.Table.prime_factors
#print axioms Early.Cover.Table.printed_8
#print axioms Early.Cover.Cases.proposition_2_5_by_cases
#print axioms Early.Cover.boundary_density
#print axioms Early.Cover.pair_equivalent
#print axioms Early.Cover.separate_tests_fail
#print axioms Early.SumProduct.inverse_small
#print axioms Early.SumProduct.inverse_three
#print axioms Early.SumProduct.Fan.Rows.two
#print axioms Early.SumProduct.projection
#print axioms Early.SumProduct.theorem_1_1
#print axioms Early.SumProduct.corollary_3_4
#print axioms Early.SumProduct.corollary_2_5_lower
#print axioms Early.SumProduct.Paths.checked4
#print axioms Early.SumProduct.Paths.checked5
#print axioms Early.SumProduct.Paths.checked6
#print axioms Early.SumProduct.Paths.checked7
#print axioms Early.SumProduct.corollary_2_2
#print axioms Early.SumProduct.Paths.sum_side
#print axioms Early.SumProduct.Paths.count_paths
#print axioms Early.SumProduct.Freiman.progression
#print axioms Early.SumProduct.lemma_2_4
#print axioms Early.SumProduct.reciprocal_example
#print axioms Early.Cover.Table.summary_9
#print axioms Early.Cover.Table.summary_10
#print axioms Early.SumProduct.theorem_2_1
#print axioms Early.SumProduct.theorem_3_1
#print axioms Early.SumProduct.corollary_3_2
#print axioms Early.Ramsey.FKR.catalog
#print axioms Early.Ramsey.FKR.pent_cover
#print axioms Early.Ramsey.FKR.pent_valid
#print axioms Early.Ramsey.FKR.k15
#print axioms Early.Ramsey.FKR.k16
#print axioms Early.SumProduct.lemma_3_5_i
#print axioms Early.SumProduct.lemma_3_5_ii
#print axioms Early.SumProduct.lemma_3_5_iii
#print axioms Early.SumProduct.corollary_3_6_i
#print axioms Early.SumProduct.corollary_3_6_ii
#print axioms Early.SumProduct.corollary_3_6_iii
#print axioms Early.SumProduct.corollary_3_7
#print axioms Early.SumProduct.extra_minus_three
#print axioms Early.SumProduct.extra_minus_three_halves
#print axioms Early.Ramsey.FKR.no_host
#print axioms Early.Ramsey.FKR.ramsey62
#print axioms Early.Ramsey.FKR.four_le_gap
#print axioms Early.Ramsey.corollary_7_2_explicit
