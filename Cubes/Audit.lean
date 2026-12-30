import LottTheorems
import Lean.Util.CollectAxioms

/-! Collect transitive axiom dependencies by source module. This includes
private and generated declarations and the seven vendored Weyl modules. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`LottTheorems, `PaperLib, `TauCeti, `CubicWeyl]
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (fun n => n.isPrefixOf modName) then
      modules := modules + 1
      for name in data.constNames, info in data.constants do
        let unexpected := (← collectAxioms name).filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "Unexpected axiom dependencies in {name} from {modName}: {unexpected}"
        checked := checked + 1
        if info.isTheorem then theorems := theorems + 1
  unless modules == 48 do throwError "Expected 48 local modules, found {modules}."
  if theorems == 0 then throwError "No project theorems found."
  logInfo m!"Passed the audit of {checked} declarations ({theorems} theorems) from {modules} local modules."

open LottTheorems.Cubes
#print cubePolynomial
#print WitnessEstimate
#print CubeDifferenceFree
#print DifferenceEstimate
#check witnessEstimate
#check differenceEstimate
#print axioms witnessEstimate
#print axioms differenceEstimate
#print axioms CircleMethod.cubicWeyl_with_linear_twist
#print axioms CircleMethod.cubicWeyl_real_cutoff

#print axioms two_mul_sqrt_le_thirds
#print axioms gamma_bounds
#print axioms ramanujanProduct_eq_primitive_sum
#print axioms primePowerRamanujan_orthogonality
#print axioms ramanujanShellVector_span
#print axioms shellProjection_localWeight
#print axioms localWeight_eq_ramanujan_sum
#print axioms ramanujan_twist_eq_primitive_sum
#print axioms norm_minor_ramanujan_sum_le
#print axioms moebiusCost_prime_pow
#print axioms rankinMass_eulerProduct
#print axioms arithmeticMass_le
