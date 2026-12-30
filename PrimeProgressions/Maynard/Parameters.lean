import Maynard.Tensor
open Real Finset PrimeGaps
open PrimeGaps.M016Asymp.A1_MuClosedForm
open PrimeGaps.M016Asymp.B1_IkTensorUpperBound.SimplexIntegralBound
noncomputable section
namespace Progressions.Twins

/-- Theorem B requires an arbitrarily large quotient. We can take k as
large as needed after fixing A and T. The mean bound suffices, so the
quantitative optimization in Maynard's result is unnecessary. -/
lemma choose_parameters (B : ℝ) (hb : 0 < B) :
    ∃ A T : ℝ, 0 < A ∧ 0 < T ∧ mu A T ≤ 1/4 ∧
      B * gamma A T < (log (1+A*T)/A)^2 / 2 := by
  let A := 256*(B+1)
  have ha : 0 < A := by unfold A; positivity
  have hx : 2 ≤ exp (A/8) := by
    apply le_trans _ (add_one_le_exp (A/8))
    unfold A
    linarith
  let T := (exp (A/8)-1)/A
  have ht : 0 < T := div_pos (by linarith) ha
  have he : 1+A*T = exp (A/8) := by
    unfold T
    rw [mul_div_cancel₀ _ ha.ne']
    ring
  have hl : log (1+A*T) = A/8 := by rw [he,log_exp]
  have hi : (1+A*T)⁻¹ ≤ 1/2 := by
    rw [he,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hx
  have hi' : 0 ≤ (1+A*T)⁻¹ := by positivity
  refine ⟨A,T,ha,ht,?_,?_⟩
  · rw [mu_formula A T ha ht,hl,one_div,inv_mul_le_iff₀ ha,
      div_le_iff₀ (by linarith : 0 < 1-(1+A*T)⁻¹)]
    nlinarith [mul_le_mul_of_nonneg_left hi ha.le]
  · rw [gamma_formula A T ha ht,hl,show A/8/A = 1/8 by field_simp,
      ← mul_assoc,← div_eq_mul_one_div,one_div (1+A*T)]
    apply lt_of_le_of_lt (mul_le_of_le_one_right (by positivity : 0 ≤ B/A)
      (sub_le_self _ hi'))
    rw [div_lt_iff₀ ha]
    unfold A
    linarith

lemma tensor_ratio {n : ℕ} {P B γ q : ℝ} (hP : 0 < P) (_hb : 0 < B) (hg : 0 < γ)
    (hq : B * γ < q^2/2) :
    B * (γ/P)^(n+1) < P * ((q/P)^2 * ((γ/P)^n / 2)) := by
  have h := mul_lt_mul_of_pos_right hq (by positivity : 0 < (γ/P)^n / P)
  calc
    _ = B * γ * ((γ/P)^n / P) := by rw [pow_succ]; ring
    _ < _ := h
    _ = _ := by field_simp

end Progressions.Twins
