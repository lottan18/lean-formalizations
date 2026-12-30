import LottTheorems.Cubes.WeightVariation
import LottTheorems.Cubes.Periodic
import LottTheorems.Cubes.Kernel
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Abel summation for the cubic major arcs

Fan–Lott–Magyar–Matolcsi–Ruzsa, proof of Lemma 4.2.
-/

open Finset MeasureTheory
namespace LottTheorems.Cubes
noncomputable section

/-- The real part of the Archimedean integral is the paper's kernel. -/
theorem integral_oscillatingWeight_re {X : ℝ} (hX : 0 < X) (β : ℝ) :
    (∫ t in (0:ℝ)..X, oscillatingWeight X β t).re = majorArcKernel (β*X^3) := by
  rw [← weighted_cubic_integral_eq_kernel hX, intervalIntegral.integral_of_le hX.le,
    intervalIntegral.integral_of_le hX.le]
  have hi : IntegrableOn (oscillatingWeight X β) (Set.Ioc 0 X) :=
    (differentiable_oscillatingWeight X β).continuous.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  trans ∫ t in Set.Ioc 0 X, (oscillatingWeight X β t).re
  · exact (integral_re hi).symm
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  simp only [oscillatingWeight, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    smoothCubicWeight_eq X t hX]

/-- Abel summation with a linear main term and bounded discrepancy. -/
theorem norm_sum_weight_sub_mean_integral {X D : ℝ} (hX : 0 ≤ X) (c : ℕ → ℂ)
    (M : ℂ) (H : ℝ → ℂ) (hHX : H X = 0)
    (hd : Differentiable ℝ H) (hcd : Continuous (deriv H))
    (hdisc : ∀ t ∈ Set.Icc 0 X, ‖(∑ k ∈ Icc 0 ⌊t⌋₊, c k) - (t : ℂ)*M‖ ≤ D) :
    ‖(∑ k ∈ Icc 0 ⌊X⌋₊, H k * c k) - (∫ t in (0:ℝ)..X, H t) * M‖ ≤
      (∫ t in (0:ℝ)..X, ‖deriv H t‖) * D := by
  let A (t : ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊, c k
  have hdi : IntegrableOn (deriv H) (Set.Icc 0 X) := hcd.continuousOn.integrableOn_Icc
  have hA : IntervalIntegrable (fun t => deriv H t * A t) volume 0 X :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hX).mpr
      (integrableOn_mul_sum_Icc c (m := 0) (by norm_num : (0 : ℝ) ≤ 0) hdi)
  have hline : IntervalIntegrable (fun t : ℝ => deriv H t * ((t : ℂ)*M)) volume 0 X :=
    (hcd.mul (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable ..
  have hsum : (∑ k ∈ Icc 0 ⌊X⌋₊, H k*c k) = -(∫ t in (0:ℝ)..X, deriv H t * A t) := by
    rw [sum_mul_eq_sub_integral_mul c hX (fun t _ => hd t) hdi, hHX, zero_mul, zero_sub,
      intervalIntegral.integral_of_le hX]
  have hlin : (∫ t in (0:ℝ)..X, H t)*M = -(∫ t in (0:ℝ)..X, deriv H t * ((t : ℂ)*M)) := by
    have hv (t : ℝ) : HasDerivAt (fun u : ℝ => (u:ℂ)*M) M t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const M)
    have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := X)
      (fun t _ => (hd t).hasDerivAt) (fun t _ => hv t)
      (hcd.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
    simpa [hHX, intervalIntegral.integral_mul_const] using he
  have he : (∑ k ∈ Icc 0 ⌊X⌋₊, H k*c k) - (∫ t in (0:ℝ)..X, H t)*M =
      -(∫ t in (0:ℝ)..X, deriv H t * (A t-(t:ℂ)*M)) := by
    simp_rw [mul_sub]
    rw [hsum, hlin, intervalIntegral.integral_sub hA hline]
    abel
  rw [he, norm_neg, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.norm_integral_le_of_norm_le hX
  · filter_upwards with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hdisc t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)
  · exact (hcd.norm.mul continuous_const).intervalIntegrable ..

/-- In the sum over multiples of f, the discrepancy costs O(fq), regardless
of the shape of a period of the unit-bounded phase. -/
theorem norm_sum_oscillating_multiples {X : ℝ} (hX : 0 < X) (β : ℝ) {f q : ℕ}
    (hf : 0 < f) (hq : 0 < q) (phase : ℕ → ℂ) (hp : Function.Periodic phase q)
    (hphase : ∀ n, ‖phase n‖ ≤ 1) :
    ‖(∑ n ∈ range ⌊X⌋₊, oscillatingWeight X β (n+1) *
      ((f : ℂ) * (if f ∣ n+1 then phase ((n+1)/f) else 0))) -
      (∫ t in (0:ℝ)..X, oscillatingWeight X β t) * periodMean q phase‖ ≤
      (42/X + 36*Real.pi* |β| *X^2) * (2*(f:ℝ)*(q:ℝ)+1) := by
  let c : ℕ → ℂ
    | 0 => 0
    | n+1 => (f : ℂ) * (if f ∣ n+1 then phase ((n+1)/f) else 0)
  have hpartial (t : ℝ) :
      (∑ k ∈ Icc 0 ⌊t⌋₊, c k) =
        (f : ℂ) * ∑ n ∈ range ⌊t⌋₊, if f ∣ n+1 then phase ((n+1)/f) else 0 := by
    rw [← Nat.range_succ_eq_Icc_zero, sum_range_succ', mul_sum]
    simp [c]
  have h := norm_sum_weight_sub_mean_integral hX.le c (periodMean q phase)
    (oscillatingWeight X β) (oscillatingWeight_endpoint hX β)
    (differentiable_oscillatingWeight X β) (continuous_deriv_oscillatingWeight X β)
    (fun t ht => by rw [hpartial]; exact norm_sum_multiples_sub_mean_real hf hq phase hp hphase ht.1)
  rw [← Nat.range_succ_eq_Icc_zero, sum_range_succ'] at h
  simp only [c, Nat.cast_succ, mul_zero, add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (integral_norm_deriv_oscillatingWeight hX β)
    (by positivity))

/-- Partial summation for the precise cubic progression phase used in
Lemma 4.2, before summing the Möbius coefficients. -/
theorem norm_sum_oscillating_cubic_divisors {X : ℝ} (hX : 0 < X) (β : ℝ) {f q : ℕ}
    (hf : 0 < f) [NeZero q] (a : ZMod q) :
    ‖(∑ n ∈ range ⌊X⌋₊, oscillatingWeight X β (n+1) * ((f : ℂ) *
      (if f ∣ n+1 then ZMod.stdAddChar (a*((n+1 : ℕ) : ZMod q)^3) else 0))) -
      (∫ t in (0:ℝ)..X, oscillatingWeight X β t) *
        ((∑ x : ZMod q, ZMod.stdAddChar (a*((f : ZMod q)*x)^3)) / (q : ℂ))‖ ≤
      (42/X + 36*Real.pi* |β| *X^2) * (2*(f:ℝ)*(q:ℝ)+1) := by
  let g : ZMod q → ℂ := fun x => ZMod.stdAddChar (a*((f : ZMod q)*x)^3)
  have hp : Function.Periodic (fun n : ℕ => g n) q := by
    intro n
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
  have hb (n : ℕ) : ‖g n‖ ≤ 1 := (Circle.norm_coe _).le
  have h := norm_sum_oscillating_multiples hX β hf (NeZero.pos q) (fun n : ℕ => g n) hp hb
  rw [periodMean_zmod] at h
  have hphase (n : ℕ) : (if f ∣ n+1 then ZMod.stdAddChar (a*((n+1 : ℕ):ZMod q)^3) else 0) =
      (if f ∣ n+1 then g (((n+1)/f : ℕ):ZMod q) else 0) := by
    by_cases hn : f ∣ n+1
    · simp only [if_pos hn, g, ← Nat.cast_mul, Nat.mul_div_cancel' hn]
    · simp [hn]
  simp_rw [hphase]
  exact h


end
end LottTheorems.Cubes
