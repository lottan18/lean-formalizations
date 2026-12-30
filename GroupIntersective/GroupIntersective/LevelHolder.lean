import GroupIntersective.MomentTransfer

/-! Hölder in integral powers, applied to the projection identity. -/
noncomputable section
open Finset
namespace GroupIntersective.GS

private theorem weighted_pow (H : Finset ℤ) (w f : ℤ → ℝ)
    (hw : ∀ n ∈ H, 0 ≤ w n) (hf : ∀ n ∈ H, 0 ≤ f n) {p : ℕ} (hp : 1 ≤ p) :
    (∑ n ∈ H, w n * f n)^p ≤ (∑ n ∈ H, w n)^(p-1) * ∑ n ∈ H, w n * (f n)^p := by
  let W := ∑ n ∈ H, w n
  rcases (sum_nonneg hw).eq_or_lt with h|h
  · have hz := (sum_eq_zero_iff_of_nonneg hw).mp h.symm
    have hu : ∀ n ∈ H, w n * f n = 0 := fun n hn => by simp [hz n hn]
    rw [sum_eq_zero hu,zero_pow (by omega : p ≠ 0)]
    exact mul_nonneg (pow_nonneg (sum_nonneg hw) _)
      (sum_nonneg fun n hn => mul_nonneg (hw n hn) (pow_nonneg (hf n hn) _))
  have hW : 0 < W := h
  have h₀ : ∀ n ∈ H, 0 ≤ w n / W := fun n hn => div_nonneg (hw n hn) hW.le
  have h₁ : ∑ n ∈ H, w n / W = 1 := by rw [←sum_div]; exact div_self hW.ne'
  have h₂ := (convexOn_pow p).map_sum_le (p := f) h₀ h₁ hf
  simp only [smul_eq_mul,div_mul_eq_mul_div,←sum_div,div_pow] at h₂
  refine ((div_le_iff₀ (pow_pos hW p)).mp h₂).trans ?_
  rw [←pow_sub_one_mul (by omega : p ≠ 0) W,mul_left_comm,
    div_mul_cancel₀ _ hW.ne']

theorem mass_holder {Q : Finset ℕ} (hp : ∀ i ∈ Q, 0 < i)
    {p : ℕ} (h : 1 ≤ p) (d : ℕ) {H : Finset ℤ} {g : ℤ → ℂ} {β : ℝ}
    (hg : ∑ n ∈ H, ‖g n‖ ≤ β) :
    mass (layer H g d) Q ^ p ≤ β^(p-1) *
      ∑ n ∈ H, ‖g n‖ * ‖level H g Q d (residues n)‖^p := by
  have hn : 0 ≤ mass (layer H g d) Q :=
    sum_nonneg fun _ _ => avg_nonneg fun _ _ => sq_nonneg _
  refine (pow_le_pow_left₀ hn (layer_mass_le H g d hp) p).trans ?_
  refine (weighted_pow H (fun n => ‖g n‖) (fun n => ‖level H g Q d (residues n)‖)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) h).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hg _)
    (sum_nonneg fun _ _ => by positivity)

end GroupIntersective.GS
