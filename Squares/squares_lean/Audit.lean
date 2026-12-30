import Squares
import Lean.Util.CollectAxioms

-- These applications also enforce the exact, hypothesis-free endpoint types.
example : Squares.UpperBoundClaim := Squares.upperBoundClaim
example : Squares.LowerBoundClaim := Squares.LowerTheorem.lowerBoundClaim
example : Squares.SarkozyClaim := Squares.sarkozyClaim

#print axioms Squares.upperBoundClaim
#print axioms Squares.LowerTheorem.lowerBoundClaim
#print axioms Squares.sarkozyClaim

/-!
Audit every theorem originating in a Squares or ExternalPNT module, including
private helpers and theorems in other namespaces. Reject any dependency beyond
Lean's standard logical axioms.
In particular, a theorem depending on `sorryAx` fails this audit.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (name, info) in env.constants.toList do
    let origin := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!.toString
      | none => env.mainModule.toString
    if info.isTheorem && (origin.startsWith "Squares." ||
        origin.startsWith "ExternalPNT.") then
      names := names.push name
  -- Share the dependency traversal so that common mathlib dependencies are
  -- examined once, rather than once for every project theorem.
  let collectAll : CollectAxioms.M Unit := do
    for name in names do
      CollectAxioms.collect name
  let (_, state) := (collectAll.run env).run {}
  let unexpected := state.axioms.filter fun n =>
    n != ``propext && n != ``Classical.choice && n != ``Quot.sound
  unless unexpected.isEmpty do
    throwError "Unexpected axioms in project theorems: {unexpected}"
  logInfo m!"PASS: {names.size} project theorems depend only on propext, Classical.choice, and Quot.sound."
