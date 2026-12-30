import Early.SumProductTypeI
import Early.SumProductTypeIII
import Early.SumProductRational

/-! Concrete checks on the signed and small-cardinality endpoints.
These exceptions do not affect Theorem 1.1, which uses positive
inputs of cardinality at least eight in the two-progression case. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

private theorem between_powers {x z r : ℚ} (hr : 1< |r|) (l : ℤ)
    (h₁ : |x| * |r|^l < |z|) (h₂ : |z| < |x| * |r|^(l+1)) : z ∉ orbit x r := by
  rintro ⟨i,rfl⟩
  rw [abs_mul,abs_zpow_eq] at h₁ h₂
  rcases le_or_gt i l with h|h
  · exact h₁.not_ge (mul_le_mul_of_nonneg_left
      ((zpow_right_strictMono₀ hr).monotone h) (abs_nonneg _))
  · exact h₂.not_ge (mul_le_mul_of_nonneg_left
      ((zpow_right_strictMono₀ hr).monotone (show l+1≤i by omega)) (abs_nonneg _))

theorem extra_minus_three :
    let r : ℚ := -3
    let z : ℚ := 7/3
    z ∉ orbit 1 r ∧ z ∉ orbit (-5/3) r ∧ ¬AtMostOne (TypeII r z) := by
  dsimp only
  refine ⟨between_powers (by decide +kernel) 0 (by decide +kernel) (by decide +kernel),
    between_powers (by decide +kernel) 0 (by decide +kernel) (by decide +kernel),?_⟩
  intro h
  have ht := h (a:=0) (b:= -1) (c:=0) (d:=0) (e:=2) (f:=1)
    (by unfold TypeII; decide +kernel) (by unfold TypeII; decide +kernel)
  omega

theorem extra_minus_three_halves :
    let r : ℚ := -3/2
    let z : ℚ := 1/6
    z ∉ orbit 1 r ∧ z ∉ orbit (14/9) r ∧ ¬AtMostOne (TypeII r z) := by
  dsimp only
  refine ⟨between_powers (by decide +kernel) (-5) (by decide +kernel) (by decide +kernel),
    between_powers (by decide +kernel) (-6) (by decide +kernel) (by decide +kernel),?_⟩
  intro h
  have ht := h (a:=1) (b:= -1) (c:=0) (d:=0) (e:=2) (f:=1)
    (by unfold TypeII; decide +kernel) (by unfold TypeII; decide +kernel)
  omega

theorem negative_orbit_example :
    (-1:ℚ) ∉ orbit 1 2 ∧ ¬AtMostOne (TypeIII (2:ℚ) (-1)) := by
  constructor
  · rintro ⟨i,hi⟩
    linarith [zpow_pos (by norm_num : (0:ℚ)<2) i]
  · intro h
    have ht := h (a:=1) (b:=0) (c:=1) (d:=2) (e:=0) (f:=2)
      (by unfold TypeIII; decide +kernel) (by unfold TypeIII; decide +kernel)
    omega

theorem even_two_example :
    let A := geometric (1:ℚ) 3 1 ∪ geometric (2:ℚ) 3 1
    A.card=2 ∧ (A+A).card=3 ∧ 2*(A+A).card+3*A.card < A.card^2+10 := by
  decide +kernel

end Early.SumProduct
