import OddPowers
import Lean.Util.CollectAxioms

/-! Audit the complete import graph of the supplied project. We select
by module, including private declarations and lemmas outside the project's
namespaces. Explicit assumptions on a theorem appear in its type. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`OddPowers, `PaperLib, `TauCeti]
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


#print OddPowers.Avoids
#print OddPowers.weylSize
#print OddPowers.WeylBound
#print OddPowers.Admissible
#print OddPowers.save
#print OddPowers.Upper
#print OddPowers.common
#print OddPowers.AvoidsMixed
#print OddPowers.UpperMixed
#print OddPowers.Witness
#check OddPowers.Admissible.limit
#check OddPowers.classical_admissible
#check OddPowers.theorem_1_1
#check OddPowers.theorem_1_1_classical
#check OddPowers.cubic
#check OddPowers.quintic
#check OddPowers.greedy_lower
#check OddPowers.theorem_1_2
#check OddPowers.theorem_1_2_classical
#check OddPowers.equation_1_9
#check OddPowers.equation_1_9_classical
#check OddPowers.vdc_witness
#check OddPowers.vdc_witness_classical
#print axioms OddPowers.classical_admissible
#print axioms OddPowers.theorem_1_1
#print axioms OddPowers.theorem_1_1_classical
#print axioms OddPowers.cubic
#print axioms OddPowers.quintic
#print axioms OddPowers.greedy_lower
#print axioms OddPowers.theorem_1_2
#print axioms OddPowers.theorem_1_2_classical
#print axioms OddPowers.equation_1_9
#print axioms OddPowers.equation_1_9_classical
#print axioms OddPowers.vdc_witness
#print axioms OddPowers.vdc_witness_classical
#print OddPowers.VMVT.count
#print OddPowers.VMVT.tuples
#print OddPowers.VMVT.moment
#check OddPowers.VMVT.critical_decoupling
#check OddPowers.VMVT.vinogradov_mean_value
#check OddPowers.VMVT.critical
#check OddPowers.modern_admissible
#check OddPowers.theorem_1_1_modern
#check OddPowers.theorem_1_2_modern
#check OddPowers.above_quintic
#print axioms OddPowers.VMVT.critical_decoupling
#print axioms OddPowers.VMVT.vinogradov_mean_value
#print axioms OddPowers.VMVT.critical
#print axioms OddPowers.modern_admissible
#print axioms OddPowers.theorem_1_1_modern
#print axioms OddPowers.theorem_1_2_modern
#print axioms OddPowers.above_quintic
#check OddPowers.VMVT.all_degrees
#print axioms OddPowers.VMVT.all_degrees
