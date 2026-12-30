import LottTheorems.Cubes.MajorArcSummation
import LottTheorems.Cubes.MinorArcScale

/-! # Partial summation on the minor arcs (Lemma 4.3) -/
open Finset MeasureTheory
namespace LottTheorems.Cubes
noncomputable section

/-- Abel summation against h_X costs at most 42/X if all partial sums
of the sequence have norm at most B. -/
theorem weighted_sum_of_partial_sums {X B : ℝ} (hX : 0 < X) (hB : 0 ≤ B)
    (c : ℕ → ℂ) (H : ∀ M : ℕ, (M : ℝ) ≤ X → ‖∑ n ∈ Icc 1 M, c n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 ⌊X⌋₊, (smoothCubicWeight X n : ℂ) * c n‖ ≤ 42/X * B := by
  let v (n : ℕ) : ℂ := if 1 ≤ n then c n else 0
  have hs {M : ℕ} (g : ℕ → ℂ) :
      (∑ n ∈ Icc 0 M, g n * v n) = ∑ n ∈ Icc 1 M, g n * c n := by
    classical
    simp only [v, mul_ite, mul_zero, ← sum_filter]
    congr 1
    ext n
    simp only [mem_filter, mem_Icc]
    omega
  have hpartial (t : ℝ) (ht : t ∈ Set.Icc 0 X) :
      ‖(∑ n ∈ Icc 0 ⌊t⌋₊, v n) - (t : ℂ)*0‖ ≤ B := by
    have e := hs (M := ⌊t⌋₊) (fun _ => 1)
    simp only [one_mul] at e
    simpa only [mul_zero, sub_zero, e] using (H ⌊t⌋₊ ((Nat.floor_le ht.1).trans ht.2))
  have h := norm_sum_weight_sub_mean_integral hX.le v 0 (oscillatingWeight X 0)
    (oscillatingWeight_endpoint hX 0) (differentiable_oscillatingWeight X 0)
    (continuous_deriv_oscillatingWeight X 0) hpartial
  rw [hs] at h
  have hv := integral_norm_deriv_oscillatingWeight hX 0
  simp only [abs_zero, mul_zero, zero_mul, add_zero] at hv
  simpa only [oscillatingWeight, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
    mul_one, sub_zero] using h.trans (mul_le_mul_of_nonneg_right hv hB)

/-- The weighted bound deduced from (32), uniform in the sequence whenever
it satisfies the given Weyl estimate at the same denominator. -/
theorem weighted_sum_of_weyl {ε X Q q C : ℝ} (hε : 0 ≤ ε)
    (hC : 0 ≤ C) (hQ : 0 < Q) (hQX : Q ≤ X) (hQq : Q ≤ q) (hq : q ≤ X^3/Q)
    (c : ℕ → ℂ) (hweyl : ∀ M : ℕ, 0 < M → (M : ℝ) ≤ X →
      ‖∑ n ∈ Icc 1 M, c n‖ ≤ C * (M : ℝ)^(1+ε) *
        (q⁻¹+(M : ℝ)⁻¹+q/(M : ℝ)^3)^(1/4 : ℝ)) :
    ‖∑ n ∈ Icc 1 ⌊X⌋₊, (smoothCubicWeight X n : ℂ) * c n‖ ≤
      (42 * C * 3^(1/4 : ℝ)) * X^ε * Q^(-(1/4 : ℝ)) := by
  have hX := hQ.trans_le hQX
  let B := C * (3^(1/4 : ℝ) * X^(1+ε) * Q^(-(1/4 : ℝ)))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpart (M : ℕ) (hM : (M : ℝ) ≤ X) : ‖∑ n ∈ Icc 1 M, c n‖ ≤ B := by
    cases M with
    | zero => simpa using hB
    | succ M =>
      have h := hweyl (M+1) (Nat.succ_pos _) hM
      rw [mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_left (weyl_rhs_minor_arc hε
        (Nat.cast_pos.mpr (Nat.succ_pos M)) hM hQ hQX hQq hq) hC)
  refine (weighted_sum_of_partial_sums hX hB c hpart).trans_eq ?_
  dsimp [B]
  rw [Real.rpow_add hX, Real.rpow_one]
  field_simp

end
end LottTheorems.Cubes
