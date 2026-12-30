import Freiman
import Lean.Util.CollectAxioms

#check Freiman.three_k_minus_four
#print axioms Freiman.three_k_minus_four
#check Freiman.three_k_minus_three
#print axioms Freiman.three_k_minus_three
#check Freiman.products_two
#print axioms Freiman.products_two
#check Freiman.products_three
#print axioms Freiman.products_three

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ok : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`Freiman, `Early]
  let mut n : Nat := 0
  let mut th : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (fun r => r.isPrefixOf modName) then
      n := n+1
      for decl in data.constNames, c in data.constants do
        let unknown := (← collectAxioms decl).filter fun ax => !ok.contains ax
        unless unknown.isEmpty do throwError "Unexpected axioms for {decl} {unknown}"
        if c.isTheorem then th := th+1
  unless n == 50 do throwError "Unexpected module count {n}"
  logInfo m!"Passed. Audited {th} theorems in {n} local modules."
