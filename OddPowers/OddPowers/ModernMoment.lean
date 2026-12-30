import OddPowers.ModernRational

/-! A direct inequality in terms of the Vinogradov mean value.
No mean value theorem has been used up to this point. -/

noncomputable section
open Finset Real CircleMethod
namespace OddPowers.Modern
open VMVT
variable {P q d k s : ℕ} {a : ℤ} {α : ℝ}

def constant (d s : ℕ) : ℝ := 24^2 * scale (d+1) * (s:ℝ)^(d+1)

theorem constant_pos (hs : 1 ≤ s) (d : ℕ) : 0 < constant d s := by
  have := scale_pos (d+1)
  unfold constant
  positivity

theorem moment_bound (hs : 1 ≤ s) (hd : 1 ≤ d) (he : 2*s = d*(d+1))
    (hP : 1 ≤ P) (hq : 1 ≤ q) (hQ : q ≤ P^(d+1))
    (ha : IsCoprime a (q:ℤ)) (hα : |α - a/q| ≤ 1/(q:ℝ)^2) :
    ‖∑ n ∈ Icc 1 P, term (d+1) α n‖^(2*s) ≤
      constant d s * VMVT.count d s (2*P) * (2*(P:ℝ))^s *
      (1+log P)^3 * factor (d+1) P q := by
  obtain ⟨r,_,hr⟩ := reduce hs hP d α
  have h := second_moment P r d s α
  have hrow := row_estimate hs hd hP hq hQ ha hα
  have hsize : ((box s P d).card:ℝ) * length s P d =
      (s:ℝ)^(d+1)*(2*(P:ℝ))^s := by exact_mod_cast (box_size (P:=P) he)
  apply le_of_mul_le_mul_left _ (show 0 < (P:ℝ)^2 by positivity)
  rw [mul_comm 2 s,pow_mul,← mul_pow]
  apply hr.trans
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hrow (by positivity)) (by positivity))) (by positivity))
    (sq_nonneg _))
  unfold constant
  linear_combination ((P:ℝ)^2 * 24^2 * scale (d+1) *
    VMVT.count d s (2*P) * (1+log P)^3 * factor (d+1) P q) * hsize

end OddPowers.Modern
end
