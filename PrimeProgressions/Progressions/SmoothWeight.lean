import Progressions.Frequency
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A smooth, compactly supported choice of the cutoff in §2.
Its derivative has unit energy on the positive half-line. -/

open MeasureTheory Real Set Filter
open scoped ContDiff
noncomputable section
namespace Progressions.Selberg

def g : ContDiffBump (1/2 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

lemma g_zero {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) : g x = 0 := by
  apply g.zero_of_le_dist
  rw [Real.dist_eq]
  change 1/2 ≤ |x-1/2|
  rcases h with h|h
  · exact le_trans (by linarith) (neg_le_abs _)
  exact le_trans (by linarith) (le_abs_self _)

lemma bump_size (n : ℕ) :
    1/2 ≤ (∫ x in (0:ℝ)..1, g x ^ n) ∧ (∫ x in (0:ℝ)..1, g x ^ n) ≤ 1 := by
  have h : IntervalIntegrable (fun x => g x ^ n) MeasureTheory.volume 0 1 :=
    (g.continuous.pow n).intervalIntegrable _ _
  constructor
  · have he : (∫ x in (1/4:ℝ)..3/4, g x ^ n) = (∫ _x in (1/4:ℝ)..3/4, (1:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      have hm : x ∈ Metric.closedBall (1/2 : ℝ) g.rIn := by
        rw [Metric.mem_closedBall,Real.dist_eq]
        change |x-1/2| ≤ 1/4
        rw [abs_le]
        constructor <;> linarith [hx.1,hx.2]
      change g x ^ n = 1
      rw [g.one_of_mem_closedBall hm,one_pow]
    have ht := intervalIntegral.integral_mono_interval
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 3/4)
      (by norm_num : (3/4:ℝ) ≤ 1) (Eventually.of_forall fun _ => pow_nonneg g.nonneg n) h
    rw [he,intervalIntegral.integral_const] at ht
    norm_num at ht
    exact ht
  have ht := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) h
    (intervalIntegrable_const (c:=(1:ℝ))) (fun _ _ => pow_le_one₀ g.nonneg g.le_one)
  simpa using ht

def energy := ∫ x in (0:ℝ)..1, g x ^ 2
def χ (x : ℝ) := (∫ u in x..x+1, g u) / √energy

lemma energy_pos : 0 < energy := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (bump_size 2).1

lemma vanish {x : ℝ} (h : x ≤ -1 ∨ 1 ≤ x) : χ x = 0 := by
  have he : (∫ t in x..x+1, g t) = (∫ _t in x..x+1, (0:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    apply g_zero
    rcases h with h|h
    · exact Or.inl (by linarith [hy.2])
    exact Or.inr (h.trans hy.1)
  simp [χ,he]

theorem cutoff : Cutoff χ := by
  refine ⟨?_,fun x hx => vanish (.inr hx.le)⟩
  rw [χ,zero_add,le_div_iff₀ (Real.sqrt_pos.mpr energy_pos)]
  have hh := (bump_size 1).1
  simp only [pow_one] at hh
  exact (mul_le_of_le_one_right (by norm_num) (sqrt_le_one.mpr (bump_size 2).2)).trans hh

lemma compact : HasCompactSupport χ := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  intro x hx
  by_contra h
  apply hx
  apply vanish
  simp only [mem_Icc,not_and] at h
  grind


theorem differentiates (x : ℝ) : HasDerivAt χ ((g (x+1) - g x)/√energy) x := by
  let F : ℝ → ℝ := fun t => ∫ y in (0:ℝ)..t, g y
  have hf (t : ℝ) : HasDerivAt F (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (g.continuous.intervalIntegrable 0 t)
      (g.continuous.stronglyMeasurableAtFilter _ _) g.continuous.continuousAt
  have he : χ = fun t => (F (t+1) - F t) / √energy := by
    funext t
    have h := intervalIntegral.integral_add_adjacent_intervals
      (g.continuous.intervalIntegrable (μ:=MeasureTheory.volume) 0 t)
      (g.continuous.intervalIntegrable t (t+1))
    unfold χ F
    rw [← h,add_sub_cancel_left]
  rw [he]
  have ht := (hf (x+1)).comp x ((hasDerivAt_id' x).add_const 1)
  rw [mul_one] at ht
  exact (ht.sub (hf x)).div_const _

theorem smooth : ContDiff ℝ ∞ χ := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (differentiates x).differentiableAt,?_⟩
  rw [show deriv χ = fun x => (g (x+1)-g x)/√energy from
    funext fun x => (differentiates x).deriv]
  have hg : ContDiff ℝ ∞ g := g.contDiff
  exact ((hg.comp (contDiff_id.add contDiff_const)).sub hg).div_const _

theorem bounded : ∃ A : ℝ, ∀ x, |χ x| ≤ A := by
  simpa only [Real.norm_eq_abs] using compact.exists_bound_of_continuous smooth.continuous

theorem normalize : (∫ x in Ioi (0:ℝ), (deriv χ x)^2) = 1 := by
  have hg : (∫ x in Ioi (0:ℝ), g x ^ 2) = energy := by
    have hs : ∀ S : Set ℝ, (∀ x : ℝ, 0 < x → x < 1 → x ∈ S) →
        (∫ x in S, g x ^ 2) = ∫ x, g x ^ 2 := by
      intro S hS
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [g_zero (by by_contra! h; exact hx (hS x h.1 h.2)),zero_pow (by decide : 2 ≠ 0)]
    rw [hs (Ioi 0) (fun _ h _ => h),energy,intervalIntegral.integral_of_le zero_le_one,
      hs (Ioc 0 1) (fun _ h h' => ⟨h,h'.le⟩)]
  have he : ∀ x ∈ Ioi (0:ℝ), (deriv χ x)^2 = g x ^ 2 / energy := by
    intro x hx
    rw [(differentiates x).deriv,g_zero (Or.inr (le_add_of_nonneg_left (le_of_lt hx))),
      zero_sub,div_pow,neg_sq,Real.sq_sqrt energy_pos.le]
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_div,hg,div_self energy_pos.ne']

end Progressions.Selberg
