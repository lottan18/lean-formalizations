import GroupIntersective.RiceComplete
import PaperLib.NumberTheory.ExponentialSum.PolynomialWeilBound

/-! # Finite-field input for Section 7

Specialize Google DeepMind's PaperLib proof of the Weil bound
to nonconstant polynomials of degree below p over ℤ/pℤ. -/
namespace GroupIntersective

theorem Rice.finiteFieldWeil : Rice.FiniteFieldWeil := by
  intro p hp ψ hψ P h1 h2
  exact ExponentialSum.norm_sum_addChar_poly_le_of_lt p hψ h1 h2

theorem theorem_B_i {h : Polynomial ℤ} (hi : IsIntersective h)
    (hk : 2 ≤ h.natDegree) : Theorem_B_i hi :=
  Rice.theorem_B_i Rice.finiteFieldWeil hi hk

theorem theorem_1_1 : Theorem_1_1 :=
  Rice.theorem_1_1_of_weil Rice.finiteFieldWeil

end GroupIntersective
