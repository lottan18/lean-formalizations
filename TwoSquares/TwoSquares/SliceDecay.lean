import TwoSquares.Slices

/-! Uniform integrated derivative bounds in the two compact coordinates. -/
noncomputable section
namespace TwoSquares.Paper
open MeasureTheory Real Filter
open scoped ContDiff

def cost (f : ℝ → ℂ) (n : ℕ) := ∫ x, ‖iteratedDeriv n f x‖

theorem cost_add {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) (hd : HasCompactSupport g) (a : ℂ) (n : ℕ) :
    cost (f + fun x => a * g x) n ≤ cost f n + ‖a‖ * cost g n := by
  have hle : (n:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hi := ((hf.continuous_iteratedDeriv n hle).integrable_of_hasCompactSupport
    (μ:=volume) (compact_iter hc n)).norm
  have hj := ((hg.continuous_iteratedDeriv n hle).integrable_of_hasCompactSupport
    (μ:=volume) (compact_iter hd n)).norm.const_mul ‖a‖
  unfold cost
  rw [← integral_const_mul, ← integral_add hi hj]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hi.add hj)
  refine Eventually.of_forall fun x => ?_
  dsimp only [Pi.add_apply]
  rw [iteratedDeriv_add ((hf.of_le hle).contDiffAt) (((contDiff_const.mul hg).of_le hle).contDiffAt),
    iteratedDeriv_const_mul _ (hg.of_le hle).contDiffAt, ← norm_mul]
  exact norm_add_le _ _

theorem uniform_cost (n : ℕ) (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (b : ℝ) (hb : b ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t y, cost (slice u b t y) n ≤ C * (1+|t|)^n := by
  induction n generalizing u b with
  | zero =>
    refine ⟨∫ x, ‖u x‖, integral_nonneg fun _ => norm_nonneg _, fun t y => ?_⟩
    rw [cost, iteratedDeriv_zero, pow_zero, mul_one]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hu.continuous.integrable_of_hasCompactSupport hc).norm
      (Eventually.of_forall fun x => slice_bound u hb t y x)
  | succ n ih =>
    have hu' : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.mp hu).2
    have hx : HasCompactSupport (multX u) := hc.mul_left
    obtain ⟨C,hC,hf⟩ := ih _ hu' hc.deriv b hb
    obtain ⟨D,hD,hg⟩ := ih _ (multX_smooth hu) hx (b-1) (by linarith)
    refine ⟨C+4*π*|b| *D, by positivity, fun t y => ?_⟩
    have ht : ‖factor b t‖ = 4*π*|b| *|t| := by
      simp [factor, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      ring
    unfold cost
    rw [iteratedDeriv_succ', slice_deriv hu]
    apply (cost_add (slice_smooth hu' b t y) (slice_smooth (multX_smooth hu) (b-1) t y)
      (slice_compact hc.deriv _ _ _) (slice_compact hx _ _ _) (factor b t) n).trans
    rw [ht, pow_succ]
    apply (add_le_add (hf t y) (mul_le_mul_of_nonneg_left (hg t y) (by positivity :
      0 ≤ 4*π*|b| *|t|))).trans
    linarith [show 0 ≤ C * (1+|t|)^n * |t| by positivity,
      show 0 ≤ 4*π*|b| *D*(1+|t|)^n by positivity]

end TwoSquares.Paper
