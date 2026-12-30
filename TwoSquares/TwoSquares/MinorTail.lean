import TwoSquares.SecondMoment
import TwoSquares.Weights

/-! # Uniform truncation in the dilation variable for the minor arcs -/
noncomputable section
namespace TwoSquares.Minor
open Finset Filter Real CircleMethod

def dilationGrid (H E : ℝ) := range (⌊H*E⌋₊+1)

theorem gauss_le_one (H : ℝ) (v : ℕ) : gauss H v ≤ 1 := by
  unfold gauss
  split
  · norm_num
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem wave_re (H θ : ℝ) (t : Finset ℕ) (p : ℕ × ℕ) :
    (wave t (gauss H) (exponent θ p.1 p.2)).re =
      ∑ v ∈ t, gauss H v * cosine (freq p v) θ := by
  rw [wave, Complex.re_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [Complex.re_ofReal_mul, ← phase_re]
  have h : stdExp (exponent θ p.1 p.2 v) = phase (freq p v) θ := by
    unfold stdExp exponent phase freq normForm
    congr 1
    push_cast
    ring
  rw [h]

theorem wave_tail {H E : ℝ} (h : 0 < H) (hE : 0 < E) (θ : ℝ) (p : ℕ × ℕ) :
    |series H p θ - (wave (dilationGrid H E) (gauss H) (exponent θ p.1 p.2)).re| ≤
    exp (-(E^2/2)) * (1 + 2*H^2) := by
  rw [wave_re]
  let t := dilationGrid H E
  let f (v : ℕ) := gauss H v * cosine (freq p v) θ
  let g (v : ℕ) := if v ∈ t then f v else 0
  let k (v : ℕ) := exp (-(E^2/2)) * ratio H ^ v
  have hk : Summable k := (summable_geometric_of_lt_one (ratio_bounds h).1
    (ratio_bounds h).2).mul_left _
  have hg : Summable g := summable_of_ne_finset_zero (s := t) (by
    intro v hv; exact if_neg hv)
  have hsum : ∑' v, g v = ∑ v ∈ t, f v := by
    rw [tsum_eq_sum (s := t) (fun v hv ↦ show g v = 0 from if_neg hv)]
    exact sum_congr rfl fun v hv ↦ if_pos hv
  have he (v : ℕ) : ‖f v - g v‖ ≤ k v := by
    by_cases hv : v ∈ t
    · rw [show g v = f v from if_pos hv, sub_self, norm_zero]
      unfold k ratio
      positivity
    have hlt : H*E < v := by
      apply lt_of_not_ge
      intro hv'
      exact hv (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hv')))
    rw [show g v = 0 from if_neg hv, sub_zero, Real.norm_eq_abs]
    unfold f
    rw [abs_mul, abs_of_pos (gauss_pos _ _)]
    apply (mul_le_of_le_one_right (gauss_pos _ _).le (Real.abs_cos_le_one _)).trans
    apply (gauss_majorant h v).trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (ratio_bounds h).1 v)
    apply exp_le_exp.mpr
    apply neg_le_neg
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ H*E) hlt.le 2
    field_simp
    linarith
  change |(∑' v, f v) - ∑ v ∈ t, f v| ≤ _
  have hf : Summable f := cosine_summable h (freq p) θ
  rw [← hsum, ← Summable.tsum_sub hf hg, ← Real.norm_eq_abs]
  have hs := (hf.sub hg).norm
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum he hk).trans
  unfold k
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (ratio_sum_le h) (exp_pos _).le

theorem tail_small {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ H : ℝ in atTop, exp (-((H^τ)^2/2)) * (1 + 2*H^2) ≤ 3 := by
  have hτ : 0 < τ*2 := by positivity
  have he := (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ) < 1/2)
    (-2 / (τ*2))).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop hτ).eventually he] with H hh h
  have hp : 0 < H := by linarith
  have hs : H^(τ*2) = (H^τ)^2 := by rw [Real.rpow_mul hp.le]; norm_num
  have hr : (H^(τ*2))^(-2/(τ*2)) = (H^2)⁻¹ := by
    rw [← Real.rpow_mul hp.le, show τ*2*(-2/(τ*2)) = -2 by field_simp, Real.rpow_neg hp.le]
    norm_num
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, hr,
    abs_of_pos (by positivity : 0 < (H^2)⁻¹)] at h
  rw [hs] at h
  have hw : exp (-((H^τ)^2/2)) ≤ (H^2)⁻¹ := by
    rw [show -((H^τ)^2/2) = -(1/2)*(H^τ)^2 by ring]
    exact h
  apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 1+2*H^2)).trans
  field_simp
  nlinarith

open Profile in
theorem F_bound (u : Profile) {H E : ℝ} (h : 0 < H) (hE : 0 < E) (hu : 0 < u.total H)
    (ht : exp (-(E^2/2)) * (1 + 2*H^2) ≤ 3) (θ : ℝ) :
    |u.F H θ| ≤ (|truncated (grid H) (dilationGrid H E) (u.prob H) (gauss H) θ| + 3) / Z H := by
  let D := u.window H h hu
  let V := dilationGrid H E
  let f (p : ℕ × ℕ) := (wave V (gauss H) (exponent θ p.1 p.2)).re
  have ht' : truncated (grid H) V (u.prob H) (gauss H) θ = ∑ p ∈ D.points, D.w p * f p := by
    apply sum_congr rfl
    intro p _
    simp only [prob, D, window, f, div_mul_div_comm, sq]
  rw [u.F_eq_transform h hu, Window.transform, abs_div, abs_of_pos (Z_pos h), ht']
  apply div_le_div_of_nonneg_right _ (Z_pos h).le
  have hb : |∑ p ∈ D.points, D.w p * series H p θ - ∑ p ∈ D.points, D.w p * f p| ≤ 3 := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ p ∈ D.points, D.w p * 3 := by
        refine sum_le_sum fun p hp ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (D.nonneg _ hp)]
        exact mul_le_mul_of_nonneg_left ((wave_tail h hE θ p).trans ht) (D.nonneg _ hp)
      _ = 3 := by rw [← sum_mul, D.mass, one_mul]
  linarith [abs_sub_abs_le_abs_sub (∑ p ∈ D.points, D.w p * series H p θ)
    (∑ p ∈ D.points, D.w p * f p)]

end TwoSquares.Minor
