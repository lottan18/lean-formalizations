import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Interval.Finset.Nat

/-! Standard polynomial systems in the p-adic mean value argument. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace OddPowers.VMVT

def Standard (p k : ℕ) (F : ℕ → Polynomial ℤ) : Prop :=
  ∀ j ∈ Icc 1 k, Polynomial.map (Int.castRingHom (ZMod p)) (F j) = Polynomial.X ^ j

end OddPowers.VMVT
end
