import TwoSquares.MajorPaper
import TwoSquares.LogScale
import TwoSquares.Proposition63
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Fan and Lott, §§3 and 7. All orders of the major-arc estimate are
available. The weight for Theorem 1.1 uses the prescribed smooth cutoff,
the logarithmic scale (8), and renormalization after deleting both tails. -/
noncomputable section
namespace TwoSquares
open Filter Real
open scoped ContDiff

/-- Proposition 5.2. -/
theorem Paper.proposition_5_2 {u : Profile} (hu : ContDiff ℝ ∞ u.U)
    {σ : ℝ} (hs : 0 < σ) (hs' : σ < 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ θ : ℝ, Major H σ θ →
      -(C * H^(-(1/2 : ℝ))) ≤ u.F H θ :=
  u.major_lower (Paper.major_estimate hu) hs hs'

theorem Paper.combine {u : Profile} (hu : ContDiff ℝ ∞ u.U) : u.FourierBound := by
  intro δ hd
  let σ := min (δ/8) (1/8)
  have hs : 0 < σ := lt_min (by positivity) (by norm_num)
  have hs1 : σ ≤ δ/8 := min_le_left _ _
  have hs' : σ < 1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨A, ha, he⟩ := proposition_5_2 hu hs hs'
  obtain ⟨B, hb, hi⟩ := proposition_6_3 u hs hs' (half_pos hd)
  refine ⟨max A B, lt_of_lt_of_le ha (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), he, hi] with H hh h₁ h₂
  intro θ
  by_cases hm : Major H σ θ
  · apply le_trans _ (h₁ θ hm)
    exact neg_le_neg (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hh (by linarith)) (by positivity)
      (ha.le.trans (le_max_left _ _)))
  · have h := (Complex.abs_re_le_norm (paperF u.U H θ)).trans (h₂ θ hm)
    rw [u.paperF_re (by linarith : 0 < H)] at h
    apply le_trans _ (abs_le.mp h).1
    exact neg_le_neg (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le hh (by linarith)) (by positivity)
      (hb.le.trans (le_max_right _ _)))

theorem smoothProfile_fourierBound (U : ℝ → ℝ) (hs : ContDiff ℝ ∞ U)
    (hn : ∀ x, 0 ≤ U x) (ht : tsupport U = Set.Icc 1 2) :
    (smoothProfile U hs hn ht).FourierBound :=
  Paper.combine hs

namespace Paper

def cutoff : ContDiffBump (3/2:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

theorem cutoff_support : tsupport cutoff = Set.Icc 1 2 := by
  rw [cutoff.tsupport_eq,Real.closedBall_eq_Icc]
  norm_num [cutoff]

end Paper

/-- Theorem 1.1 from Theorem 3.2 on the smooth profile of §3. -/
theorem theorem_1_1 : PowerSaving := by
  have h := smoothProfile_fourierBound Paper.cutoff Paper.cutoff.contDiff
    Paper.cutoff.nonneg' Paper.cutoff_support
  exact Paper.powerSaving_of_smoothBound (Profile.smoothBound_of_fourierBound _ h)

/-- Appendix A. -/
theorem corollary_1_2 : Sarkozy := sarkozy_of_powerSaving theorem_1_1

/-- Fan–Lott, Theorem 3.2. The normalized complex transform of the full
lattice sum (3) has a uniform lower bound on the real part. Both constants
may depend on the given smooth nonnegative cutoff and on ε. -/
theorem theorem_3_2 (U : ℝ → ℝ) (hs : ContDiff ℝ ∞ U)
    (hn : ∀ x, 0 ≤ U x) (ht : tsupport U = Set.Icc 1 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧ ∀ H ≥ H₀, paperB U H 0 ≠ 0 ∧
      ∀ θ : ℝ, -(C * H^(-(1/2:ℝ)+ε)) ≤ (paperF U H θ).re := by
  let u := smoothProfile U hs hn ht
  obtain ⟨C,hC,h⟩ := smoothProfile_fourierBound U hs hn ht ε hε
  obtain ⟨H₀,hH₀⟩ := eventually_atTop.mp (h.and u.B_eventually_pos)
  refine ⟨C,max 1 H₀,hC,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro H hH
  have hh := zero_lt_one.trans_le ((le_max_left _ _).trans hH)
  obtain ⟨he,hb⟩ := hH₀ H ((le_max_right _ _).trans hH)
  change paperB u.U H 0 ≠ 0 ∧ ∀ θ : ℝ, _ ≤ (paperF u.U H θ).re
  rw [u.paperB_zero hh]
  refine ⟨Complex.ofReal_ne_zero.mpr hb.ne',fun θ => ?_⟩
  rw [u.paperF_re hh]
  exact he θ


/-- Theorem 3.2 expressed directly on the quotient circle. -/
theorem theorem_3_2_circle (U : ℝ → ℝ) (hs : ContDiff ℝ ∞ U)
    (hn : ∀ x, 0 ≤ U x) (ht : tsupport U = Set.Icc 1 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧ ∀ H ≥ H₀, paperB U H 0 ≠ 0 ∧
      ∀ θ : AddCircle (1:ℝ), -(C * H^(-(1/2:ℝ)+ε)) ≤ ((paperF_periodic U H).lift θ).re := by
  obtain ⟨C,H₀,hC,hH₀,h⟩ := theorem_3_2 U hs hn ht ε hε
  refine ⟨C,H₀,hC,hH₀,fun H hH => ⟨(h H hH).1,?_⟩⟩
  intro θ
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact (h H hH).2 t

end TwoSquares
