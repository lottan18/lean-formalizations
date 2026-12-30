import SchurLike
import Lean.Util.CollectAxioms

/-! Audit the complete import graph of the supplied project. We select
by module, including private declarations and lemmas outside the project's
namespaces. Explicit assumptions on a theorem appear in its type. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`SchurLike]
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

#print SchurLike.Solution
#print SchurLike.Good
#print SchurLike.Forces
#print SchurLike.S
#check SchurLike.lemma_2
#check SchurLike.lemma_3
#check SchurLike.proposition_4
#check SchurLike.weighted_induction
#check SchurLike.theorem_1_interval
#check SchurLike.theorem_1
#check SchurLike.equation_2
#check SchurLike.fixed_m
#check SchurLike.growing_m
#check SchurLike.lower_bound
#check SchurLike.Refined.weighted
#check SchurLike.Refined.S_le_product
#check SchurLike.sharper_product
#print axioms SchurLike.theorem_1_interval
#print axioms SchurLike.theorem_1
#print axioms SchurLike.equation_2
#print axioms SchurLike.fixed_m
#print axioms SchurLike.growing_m
#print axioms SchurLike.lower_bound
#print axioms SchurLike.sharper_product
