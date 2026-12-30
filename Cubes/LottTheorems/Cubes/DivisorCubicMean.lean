import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # The divisor mean in Lemma 4.2 -/

namespace LottTheorems.Cubes
open Finset
noncomputable section

/-- The normalized complete cubic sum for a specified residue weight. -/
def completeCubicMean {q : ℕ} [NeZero q] (a : ZMod q) (w : ZMod q → ℂ) : ℂ :=
  (∑ x, w x * ZMod.stdAddChar (a*x^3)) / q

/-- The complete residue average of the cubic phase on multiples of f. -/
def divisorCubicMean {q : ℕ} [NeZero q] (a : ZMod q) (f : ℕ) : ℂ :=
  (∑ x : ZMod q, ZMod.stdAddChar (a * ((f : ZMod q) * x)^3)) / (q : ℂ)

lemma sum_zmod_repr {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ x, f x = ∑ n ∈ Finset.range q, f (n : ZMod q) := by
  classical
  symm
  apply Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ZMod q))
  · simp
  · intro i hi j hj h
    simpa only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using h
  · intro x hx
    exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
  · simp

end
end LottTheorems.Cubes
