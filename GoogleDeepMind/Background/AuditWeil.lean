import PaperLib.NumberTheory.ExponentialSum.PolynomialWeilBound
open Polynomial
namespace GroupIntersective.Rice
def FiniteFieldWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ}, ψ ≠ 1 →
    ∀ {P : (ZMod p)[X]}, 1 ≤ P.natDegree → P.natDegree < p →
      ‖∑ x : ZMod p, ψ (P.eval x)‖ ≤
        ((P.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card (ZMod p))
theorem testFiniteFieldWeil : FiniteFieldWeil := by
  intro p hp ψ hψ P h1 h2
  exact ExponentialSum.norm_sum_addChar_poly_le_of_lt p hψ h1 h2
#print axioms testFiniteFieldWeil
#print axioms ExponentialSum.norm_sum_addChar_poly_le_of_lt
end GroupIntersective.Rice
