import TwoSquares
import Lean.Util.CollectAxioms

/-! Audit the complete import graph of the supplied project. We select
by module, including private declarations and lemmas outside the project's
namespaces. Explicit assumptions on a theorem appear in its type. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`TwoSquares]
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

#print axioms TwoSquares.theorem_1_1
#print axioms TwoSquares.corollary_1_2
#print axioms TwoSquares.theorem_3_2
#print axioms TwoSquares.theorem_3_2_circle
#print axioms TwoSquares.Paper.lemma_3_1
#print axioms TwoSquares.Local.proposition_4_1_formula
#print axioms TwoSquares.Local.proposition_4_1
#print axioms TwoSquares.Local.proposition_4_2
#print axioms TwoSquares.Local.C_crt
#print axioms TwoSquares.Local.C_sector
#print axioms TwoSquares.Paper.lemma_5_1
#print axioms TwoSquares.Paper.major_estimate
#print axioms TwoSquares.Profile.major_lower
#print axioms TwoSquares.Profile.minor_estimate
#print axioms TwoSquares.Profile.fourierBound_of_arcs
#print axioms TwoSquares.Paper.unnormalized_poisson
#print axioms TwoSquares.Paper.gaussian_tail
#print axioms TwoSquares.Window.retained_witness
#print axioms TwoSquares.Paper.powerSaving_of_smoothBound
#print axioms TwoSquares.Paper.proposition_5_2
#print axioms TwoSquares.Paper.proposition_6_3
#print axioms TwoSquares.Paper.combine
