import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

/-! The Vinogradov mean value as a count of pairs of tuples. -/

noncomputable section
open Finset
open scoped Classical
namespace OddPowers.VMVT

def tuples (s X : ℕ) : Finset (Fin s → ℕ) := Fintype.piFinset (fun _ => Icc 1 X)

def moment {s : ℕ} (x : Fin s → ℕ) (j : ℕ) : ℕ := ∑ i, (x i)^j

def count (d s X : ℕ) : ℕ :=
  (((tuples s X) ×ˢ (tuples s X)).filter
    fun p : (Fin s → ℕ) × (Fin s → ℕ) => ∀ j ∈ Icc 1 d, moment p.1 j = moment p.2 j).card

def MeanValue (d s : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ X : ℕ, 1 ≤ X → (count d s X : ℝ) ≤ C * (X:ℝ)^((s:ℝ)+ε)

end OddPowers.VMVT
end
