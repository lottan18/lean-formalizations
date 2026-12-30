import Papers.arxiv_2112_03127.Defs
import Papers.arxiv_2112_03127.FourColors
import Papers.arxiv_2112_03127.MainTheorem
import Papers.arxiv_2112_03127.OneDimBounds
import Papers.arxiv_2112_03127.SatEncoding
import Papers.arxiv_2112_03127.ThreeColors
import Papers.arxiv_2112_03127.ThreeColorsCert
import Papers.arxiv_2112_03127.ThreeColorsCertA
import Papers.arxiv_2112_03127.ThreeColorsCertB
import Papers.arxiv_2112_03127.TwoColors
import Lean.Util.CollectAxioms

/-! Audit the complete import graph of the supplied project. We select
by module, including private declarations and lemmas outside the project's
namespaces. Explicit assumptions on a theorem appear in its type. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`Papers.arxiv_2112_03127]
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

#print axioms Papers.arxiv_2112_03127.maxModifiedSchurNumber_two_three_three
