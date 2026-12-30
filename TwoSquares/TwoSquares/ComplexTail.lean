import TwoSquares.Envelope
import TwoSquares.Weight

/-! The absolute value bound for the full complex transform in §6. -/
noncomputable section
namespace TwoSquares.Minor
open Real Finset Filter CircleMethod Poisson.Gaussian Poisson.GaussianExpansion Profile

def seriesC (H : ℝ) (p : ℕ × ℕ) (θ : ℝ) :=
  ∑' v, (gauss H v:ℂ) * stdExp (exponent θ p.1 p.2 v)

theorem seriesC_summable {H : ℝ} (h : 0 < H) (θ : ℝ) (p : ℕ × ℕ) :
    Summable (fun v => (gauss H v:ℂ) * stdExp (exponent θ p.1 p.2 v)) := by
  apply Summable.of_norm
  simpa [norm_stdExp, abs_of_pos (gauss_pos H _)] using (gauss_summable h).norm

theorem seriesC_eq {H : ℝ} (hh : 0 < H) (θ : ℝ) (p : ℕ × ℕ) :
    seriesC H p θ = ((1/2:ℝ):ℂ) * ∑' k : ℤ, kernel H (θ*normForm p) k := by
  let f (n : ℤ) := kernel H (θ*normForm p) n
  have hs : Summable f := by
    unfold f
    simp_rw [kernel_eq]
    simpa only [Complex.ofReal_intCast] using integer_gaussian_summable
      (coefficient_re_pos hh (θ*normForm p))
  have hn : Summable (fun n : ℕ ↦ f n) := hs.comp_injective (Nat.cast_injective : Function.Injective ((↑) : ℕ → ℤ))
  have he (n : ℕ) : f (- (n : ℤ)) = f n := by simp [f, kernel]
  have hg : Summable (fun n : ℕ ↦ f (- (n : ℤ))) := by
    simp_rw [he]
    exact hn
  change _ = ((1/2 : ℝ):ℂ) * ∑' n : ℤ, f n
  rw [hn.tsum_of_nat_of_neg hg]
  simp_rw [he]
  have hf : f 0 = 1 := by simp [f,kernel]
  rw [hn.tsum_eq_zero_add,hf,seriesC,(seriesC_summable hh θ p).tsum_eq_zero_add]
  have hterm (v : ℕ) :
      (gauss H (v+1):ℂ) * stdExp (exponent θ p.1 p.2 (v+1)) = f ((v+1:ℕ):ℤ) := by
    simp only [f,kernel,gauss,if_neg (Nat.succ_ne_zero _),stdExp,exponent, normForm]
    push_cast
    rw [neg_div]
    congr 2
    ring
  simp_rw [hterm]
  simp [gauss, stdExp,exponent,hf]
  ring

theorem complex_tail {H E : ℝ} (h : 0 < H) (hE : 0 < E) (θ : ℝ) (p : ℕ × ℕ) :
    ‖seriesC H p θ - wave (dilationGrid H E) (gauss H) (exponent θ p.1 p.2)‖ ≤
    exp (-(E^2/2)) * (1 + 2*H^2) := by

  let t := dilationGrid H E
  let f (v : ℕ) := (gauss H v:ℂ) * stdExp (exponent θ p.1 p.2 v)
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
    rw [show g v = 0 from if_neg hv, sub_zero]
    unfold f
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gauss_pos _ _),
      norm_stdExp, mul_one]
    apply (gauss_majorant h v).trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (ratio_bounds h).1 v)
    apply exp_le_exp.mpr
    apply neg_le_neg
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ H*E) hlt.le 2
    field_simp
    linarith
  change ‖(∑' v, f v) - ∑ v ∈ t, f v‖ ≤ _
  have hf : Summable f := seriesC_summable h θ p
  rw [← hsum, ← Summable.tsum_sub hf hg]
  have hs := (hf.sub hg).norm
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum he hk).trans
  unfold k
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (ratio_sum_le h) (exp_pos _).le

end TwoSquares.Minor
