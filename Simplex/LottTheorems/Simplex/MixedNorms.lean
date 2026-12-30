import LottTheorems.Simplex.CountTelescope
import Mathlib.Analysis.Real.Sqrt

/-! The unsmoothed ℓ¹ and ℓ² bounds of the mixed inputs in §9. -/
namespace LottTheorems.Simplex
open Finset
noncomputable section

theorem sum_indicatorWeight {d N : ℕ} {A : Finset (Point d)} (hA : A ⊆ box d N) :
    ∑ x ∈ box d N, indicatorWeight A x = (A.card : ℝ) := by
  classical
  simp [indicatorWeight, Finset.inter_eq_right.mpr hA]

theorem indicatorWeight_sq {d : ℕ} (A : Finset (Point d)) (x : Point d) :
    indicatorWeight A x ^ 2 = indicatorWeight A x := by
  classical
  by_cases h : x ∈ A <;> simp [indicatorWeight,h]

/-- The exact variance of the unsmoothed balanced vertex. -/
theorem balanced_indicator_sq {d N : ℕ} {A : Finset (Point d)} (hA : A ⊆ box d N) {α : ℝ}
    (hα : (A.card : ℝ) = α*(N:ℝ)^d) :
    ∑ x ∈ box d N, (indicatorWeight A x - α)^2 = α*(1-α)*(N:ℝ)^d := by
  calc
    _ = ∑ x ∈ box d N, (indicatorWeight A x - (2*α)*indicatorWeight A x + α^2) := by
      apply sum_congr rfl
      intro x _
      rw [sub_sq,indicatorWeight_sq]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_indicatorWeight hA, sum_const,
        card_box, nsmul_eq_mul, Nat.cast_pow, hα]
      ring

/-- On [N]^d every mixed vertex has squared norm bounded by the mass of A. -/
theorem mixed_input_sq_le {K d N : ℕ} {A : Finset (Point d)} (hA : A ⊆ box d N)
    {α : ℝ} (ha0 : 0 ≤ α) (ha1 : α ≤ 1) (ha : (A.card:ℝ) = α*(N:ℝ)^d)
    (j : ℕ) (i : Fin K) :
    ∑ x ∈ box d N, (balancedInputs (fun _ => indicatorWeight A) (fun _ _ => α) j i x)^2 ≤
      α*(N:ℝ)^d := by
  by_cases hlt : i.val < j
  · simp only [balancedInputs, hlt, ↓reduceIte, indicatorWeight_sq]
    rw [sum_indicatorWeight hA,ha]
  by_cases he : i.val = j
  · simp only [balancedInputs,he,lt_irrefl,↓reduceIte]
    rw [balanced_indicator_sq hA ha]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg α]) (by positivity)
  · simp only [balancedInputs,hlt,he,↓reduceIte,sum_const,card_box,nsmul_eq_mul,Nat.cast_pow]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]) (by positivity)

/-- The ℓ² cost of all K unsmoothed vertices in Proposition 7.1. -/
theorem mixed_input_l2_product {K d N : ℕ} {A : Finset (Point d)} (hA : A ⊆ box d N)
    {α : ℝ} (ha0 : 0 ≤ α) (ha1 : α ≤ 1) (ha : (A.card:ℝ) = α*(N:ℝ)^d) (j : ℕ) :
    (∏ i : Fin K, Real.sqrt (∑ x ∈ box d N,
      (balancedInputs (fun _ => indicatorWeight A) (fun _ _ => α) j i x)^2)) ≤
        Real.sqrt (α*(N:ℝ)^d)^K := by
  calc
    _ ≤ ∏ _i : Fin K, Real.sqrt (α*(N:ℝ)^d) := Finset.prod_le_prod
      (fun _ _ => Real.sqrt_nonneg _) (fun i _ => Real.sqrt_le_sqrt (mixed_input_sq_le hA ha0 ha1 ha j i))
    _ = _ := by simp

/-- The ℓ¹ mass of the single balanced vertex is at most twice the mass of A. -/
theorem balanced_indicator_l1 {d N : ℕ} {A : Finset (Point d)} (hA : A ⊆ box d N)
    {α : ℝ} (ha0 : 0 ≤ α) (ha : (A.card:ℝ) = α*(N:ℝ)^d) :
    ∑ x ∈ box d N, |indicatorWeight A x - α| ≤ 2*α*(N:ℝ)^d := by
  calc
    _ ≤ ∑ x ∈ box d N, (indicatorWeight A x + α) := by
      apply sum_le_sum
      intro x _
      have hx : 0 ≤ indicatorWeight A x := by simp [indicatorWeight]; split <;> norm_num
      simpa [abs_of_nonneg hx,abs_of_nonneg ha0] using abs_sub (indicatorWeight A x) α
    _ = _ := by
      rw [sum_add_distrib,sum_indicatorWeight hA,sum_const,card_box,nsmul_eq_mul,Nat.cast_pow,ha]
      ring

/-- Cancelling the powers of N in the minor-arc estimate, before the choice of c. -/
theorem minor_mixed_exponents {K d L N : ℕ} {α : ℝ} (hN : 0 < N) (hα : 0 < α)
    (hKd : 2*L ≤ K*d) :
    (N:ℝ)^((K:ℝ)*d/2-2*L) * Real.sqrt (α*(N:ℝ)^d)^K =
        α^((K:ℝ)/2) * (N:ℝ)^(K*d-2*L) := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hb : 0 < α*(N:ℝ)^d := by positivity
  have hs : Real.sqrt (α*(N:ℝ)^d)^K = (α*(N:ℝ)^d)^((K:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    congr 1
    ring
  rw [hs, Real.mul_rpow hα.le (pow_nonneg hn.le _)]
  conv_lhs => rw [← Real.rpow_natCast (N:ℝ) d, ← Real.rpow_mul hn.le]
  rw [mul_left_comm, ← Real.rpow_add hn, ← Real.rpow_natCast (N:ℝ) (K*d-2*L)]
  congr 2
  rw [Nat.cast_sub hKd]
  push_cast
  ring

end
end LottTheorems.Simplex
