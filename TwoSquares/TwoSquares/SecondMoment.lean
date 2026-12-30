import TwoSquares.Mean

/-! # Weighted second moment and the finite minor-arc inequality -/
noncomputable section
namespace TwoSquares.Minor
open Finset CircleMethod

def spatial (s : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, w x * w y * (stdExp (((x : ℝ)^2+(y : ℝ)^2)*t)).re

theorem spatial_eq (s : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) :
    spatial s w t = (quad s w t ^ 2).re := by
  rw [quad, wave, sq, sum_mul_sum]
  simp only [spatial, Complex.re_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [add_mul, stdExp_add, mul_mul_mul_comm (w x : ℂ) _ (w y : ℂ),
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]

theorem spatial_neg (s : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) :
    spatial s w (-t) = spatial s w t := by
  simp only [spatial, mul_neg, stdExp_re_neg]

theorem spatial_le (s : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) :
    spatial s w t ≤ ‖quad s w t‖^2 := by
  rw [spatial_eq, ← norm_pow]
  exact Complex.re_le_norm _

theorem mean_square {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i = 1) (f : ι → ℂ) :
    (∑ i ∈ s, w i * (f i).re)^2 ≤ ∑ i ∈ s, w i * ‖f i‖^2 := by
  let c := ∑ i ∈ s, w i * (f i).re
  have h : 0 ≤ ∑ i ∈ s, (w i * ‖f i‖^2 - 2*c*(w i*(f i).re) + c^2*w i) := by
    refine sum_nonneg fun i hi ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [mul_nonneg (hw i hi) (sq_nonneg ((f i).re-c)),
      mul_nonneg (hw i hi) (sq_nonneg (f i).im)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hm] at h
  unfold c at h
  linarith

def exponent (θ : ℝ) (x y v : ℕ) := (v : ℝ)^2 * ((x : ℝ)^2 + (y : ℝ)^2) * θ

def truncated (s t : Finset ℕ) (w b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ p ∈ s ×ˢ s, (w p.1 * w p.2) * (wave t b (exponent θ p.1 p.2)).re

def correlation (s : Finset ℕ) (w b : ℕ → ℝ) (θ : ℝ) (v u : ℕ) :=
  b v * b u * spatial s w (((v : ℝ)^2 - (u : ℝ)^2) * θ)

theorem second_moment {s : Finset ℕ} (t : Finset ℕ) {w : ℕ → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hm : ∑ x ∈ s, w x = 1) (b : ℕ → ℝ) (θ : ℝ) :
    (truncated s t w b θ)^2 ≤ ∑ v ∈ t, ∑ u ∈ t, correlation s w b θ v u := by
  have hmass : ∑ p ∈ s ×ˢ s, w p.1*w p.2 = 1 := by
    rw [sum_product, ← sum_mul_sum, hm, one_mul]
  have hpos (p : ℕ × ℕ) (hp : p ∈ s ×ˢ s) : 0 ≤ w p.1*w p.2 :=
    mul_nonneg (hw _ (mem_product.mp hp).1) (hw _ (mem_product.mp hp).2)
  apply (mean_square hpos hmass (fun p ↦ wave t b (exponent θ p.1 p.2))).trans_eq
  simp only [energy, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_product, correlation, spatial]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  have he : exponent θ x y v - exponent θ x y u =
      ((x : ℝ)^2 + (y : ℝ)^2) * (((v : ℝ)^2 - (u : ℝ)^2) * θ) := by
    unfold exponent
    ring
  rw [he]
  ring

theorem finite_bound {s t : Finset ℕ} {K V : ℕ} (hk : ∀ x ∈ s, x ≤ K)
    (hv : ∀ v ∈ t, v ≤ V) {w b : ℕ → ℝ} {B : ℝ} (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ B)
    (hm : ∑ x ∈ s, w x = 1) (hb : ∀ v ∈ t, 0 ≤ b v ∧ b v ≤ 1)
    {θ : ℝ} {r : ℚ} (hr : |θ - r| ≤ 1 / (r.den : ℝ)^2) {δ : ℝ} (hd : 0 < δ) :
    (truncated s t w b θ)^2 ≤ t.card + 2 * divisorLoss V δ *
      (s.card * (B^2*(V : ℝ)^2) + 2 * divisorLoss K δ * B^2 *
      (((K : ℝ)^2 / r.den + 1) * (3*(V : ℝ)^2 + r.den * (1 + Real.log (r.den : ℝ))))) := by
  apply (second_moment t (fun x hx ↦ (hw x hx).1) hm b θ).trans
  let g (n : ℕ) := ‖quad s w (n*θ)‖^2
  have hdiag (v : ℕ) (hv : v ∈ t) : correlation s w b θ v v ≤ 1 := by
    have hz : spatial s w 0 = 1 := by simp [spatial, ← mul_sum, hm]
    simpa only [correlation, sub_self, zero_mul, hz, mul_one] using
      mul_le_one₀ (hb v hv).2 (hb v hv).1 (hb v hv).2
  have hoff (v : ℕ) (hvt : v ∈ t) (u : ℕ) (hut : u ∈ t) (h : u < v) :
      correlation s w b θ v u ≤ g (v^2-u^2) ∧ correlation s w b θ u v ≤ g (v^2-u^2) := by
    have he : correlation s w b θ u v = correlation s w b θ v u := by
      rw [correlation, correlation, ← neg_sub ((v : ℝ)^2), neg_mul, spatial_neg,
        mul_comm (b u)]
    rw [he, and_self, correlation, show g (v^2-u^2) = ‖quad s w (((v : ℝ)^2 - (u : ℝ)^2)*θ)‖^2 by
      unfold g; rw [Nat.cast_sub (Nat.pow_le_pow_left h.le 2)]; push_cast; rfl]
    apply (mul_le_mul_of_nonneg_left (spatial_le _ _ _)
      (mul_nonneg (hb v hvt).1 (hb u hut).1)).trans
    exact mul_le_of_le_one_left (sq_nonneg _)
      (mul_le_one₀ (hb v hvt).2 (hb u hut).1 (hb u hut).2)
  have hc := double_sum_bound hv (g := g) (fun _ ↦ sq_nonneg _) hdiag hoff hd
  rw [mul_one] at hc
  apply hc.trans
  have ha := average_bound hk hw hr (V^2) hd
  rw [Nat.cast_pow] at ha
  exact add_le_add_right (mul_le_mul_of_nonneg_left ha
    (mul_nonneg zero_le_two (divisorLoss_nonneg V hd))) _

end TwoSquares.Minor
