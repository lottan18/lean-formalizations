import PolynomialSzemeredi
import Lean.Util.CollectAxioms

#check PolynomialSzemeredi.polynomial_van_der_waerden
#print axioms PolynomialSzemeredi.polynomial_van_der_waerden
#check PolynomialSzemeredi.polynomial_multiple_recurrence
#print axioms PolynomialSzemeredi.polynomial_multiple_recurrence
#check PolynomialSzemeredi.polynomial_szemeredi
#print axioms PolynomialSzemeredi.polynomial_szemeredi
#check PolynomialSzemeredi.multidimensional_szemeredi
#print axioms PolynomialSzemeredi.multidimensional_szemeredi
#check PolynomialSzemeredi.szemeredi
#print axioms PolynomialSzemeredi.szemeredi
#check PolynomialSzemeredi.uniform_polynomial_count
#print axioms PolynomialSzemeredi.uniform_polynomial_count

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ok : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`PolynomialSzemeredi, `Progressions]
  let mut n : Nat := 0
  let mut th : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (fun r => r.isPrefixOf modName) then
      n := n+1
      for decl in data.constNames, c in data.constants do
        let unknown := (← collectAxioms decl).filter fun ax => !ok.contains ax
        unless unknown.isEmpty do throwError "Unexpected axioms for {decl} {unknown}"
        if c.isTheorem then th := th+1
  unless n == 73 do throwError "Unexpected module count {n}"
  logInfo m!"Passed. Audited {th} theorems in {n} local modules."
