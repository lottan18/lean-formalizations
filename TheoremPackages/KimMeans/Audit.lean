import KimMeans
import Lean.Util.CollectAxioms

#check KimMeans.lines
#print axioms KimMeans.lines
#check KimMeans.lattices
#print axioms KimMeans.lattices
#check KimMeans.flags
#print axioms KimMeans.flags

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ok : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`KimMeans, `LottTheorems, `SimplexDensity]
  let mut n : Nat := 0
  let mut th : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (fun r => r.isPrefixOf modName) then
      n := n+1
      for decl in data.constNames, c in data.constants do
        let unknown := (← collectAxioms decl).filter fun ax => !ok.contains ax
        unless unknown.isEmpty do throwError "Unexpected axioms for {decl} {unknown}"
        if c.isTheorem then th := th+1
  unless n == 103 do throwError "Unexpected module count {n}"
  logInfo m!"Passed. Audited {th} theorems in {n} local modules."
