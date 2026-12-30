import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The arithmetic summation in Lemma 8.6. The numerator estimate in Lemma
8.5 and the cut moment enter as separate hypotheses. -/
namespace LottTheorems.Simplex
open Finset MeasureTheory
open scoped BigOperators

/-- The q-sum in Lemma 8.6. The q=0 summand is suppressed by using q=n+1. -/
theorem summable_weighted_moduli (a : ℕ → ℝ) {A η γ : ℝ} (hA : 0 ≤ A)
    (hγη : γ < η) (ha : ∀ q, 0 ≤ a q)
    (h : ∀ q : ℕ, 0 < q → a q ≤ A*(q:ℝ)^(-1-η)) :
    Summable (fun n : ℕ => ((n+1:ℕ):ℝ)^γ * a (n+1)) ∧
    (∑' n : ℕ, ((n+1:ℕ):ℝ)^γ * a (n+1)) ≤
      A * ∑' n : ℕ, ((n+1:ℕ):ℝ)^(-1-η+γ) := by
  let k := -1-η+γ
  have hs : Summable (fun n : ℕ => (n:ℝ)^k) :=
    Real.summable_nat_rpow.mpr (by dsimp [k]; linarith)
  have hs' := (summable_nat_add_iff 1).mpr hs
  have H (n : ℕ) : ((n+1:ℕ):ℝ)^γ * a (n+1) ≤ A * ((n+1:ℕ):ℝ)^k := by
    let q : ℝ := (n+1:ℕ)
    have hq : 0 < q := by dsimp [q]; positivity
    calc
      _ ≤ q^γ * (A * q^(-1-η)) := mul_le_mul_of_nonneg_left (h (n+1) (by omega)) (Real.rpow_nonneg hq.le γ)
      _ = A * q^k := by rw [show k = γ + (-1-η) by dsimp [k]; ring, Real.rpow_add hq]; ring
  have hmajor : Summable (fun n : ℕ => A * ((n+1:ℕ):ℝ)^k) := hs'.mul_left A
  have hsum := Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.rpow_nonneg (by positivity) γ) (ha (n+1))) H hmajor
  refine ⟨hsum, ?_⟩
  simpa only [tsum_mul_left] using hsum.tsum_le_tsum H hmajor

/-- Combine the independent numerator sum and weighted archimedean integral
to obtain the P^{-2L} power in (8.28). -/
theorem weighted_major_moment_of_bounds {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) (a : ℕ → ℝ) (I W : X → ℝ) {A B η γ : ℝ} {L P : ℕ}
    (hA : 0 ≤ A) (hγη : γ < η) (ha : ∀ q, 0 ≤ a q)
    (hnum : ∀ q : ℕ, 0 < q → a q ≤ A*(q:ℝ)^(-1-η))
    (hW : ∀ x, 0 ≤ W x) (hI : ∀ x, 0 ≤ I x)
    (hint : (∫ x in S, (W x)^γ * I x ∂μ) ≤ B / (P:ℝ)^(2*L)) :
    (∑' n : ℕ, a (n+1) * ∫ x in S, (((n+1:ℕ):ℝ)*W x)^γ * I x ∂μ) ≤
      (A * ∑' n : ℕ, ((n+1:ℕ):ℝ)^(-1-η+γ)) * (B/(P:ℝ)^(2*L)) := by
  let J := ∫ x in S, (W x)^γ * I x ∂μ
  have hJ : 0 ≤ J := integral_nonneg (fun x => mul_nonneg (Real.rpow_nonneg (hW x) _) (hI x))
  have hq (n : ℕ) : (∫ x in S, (((n+1:ℕ):ℝ)*W x)^γ * I x ∂μ) =
      ((n+1:ℕ):ℝ)^γ * J := by
    simp_rw [Real.mul_rpow (by positivity : 0 ≤ ((n+1:ℕ):ℝ)) (hW _), mul_assoc,
      integral_const_mul]
    rfl
  simp_rw [hq]
  have hm (n : ℕ) : a (n+1) * (((n+1:ℕ):ℝ)^γ * J) =
      (((n+1:ℕ):ℝ)^γ * a (n+1)) * J := by ring
  simp_rw [hm, tsum_mul_right]
  have htot := (summable_weighted_moduli a hA hγη ha hnum).2
  exact mul_le_mul htot hint hJ (mul_nonneg hA (tsum_nonneg (fun n => Real.rpow_nonneg (by positivity) _)))

end LottTheorems.Simplex
