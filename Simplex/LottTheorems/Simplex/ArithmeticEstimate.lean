import LottTheorems.Simplex.ArithmeticUniform
import LottTheorems.Simplex.ArithmeticDoubling

/-! # The complete-sum matrix estimates (8.9) and (8.10) -/

namespace LottTheorems.Simplex
open Finset Matrix
open scoped Classical
noncomputable section

private theorem matrixWeight_double_le {s t q : ℕ} [NeZero q] (τ : ℝ) (hτ : 0 ≤ τ)
    (M : Matrix (Fin s) (Fin t) (ZMod q)) :
    matrixWeight τ (2 • M) ≤ (2^s:ℝ)^τ * matrixWeight τ M := by
  have hx : 0 < (matrixImageCard M : ℝ) := by exact_mod_cast matrixImageCard_pos M
  have h := matrixImageCard_le_two_pow_mul M
  have h' : (matrixImageCard M:ℝ) ≤ (2^s:ℝ) * (matrixImageCard (2 • M):ℝ) := by exact_mod_cast h
  have hc : 0 < (2^s:ℝ) := by positivity
  have hi := Real.rpow_le_rpow_of_nonpos hx h' (neg_nonpos.mpr hτ)
  rw [Real.mul_rpow hc.le (Nat.cast_nonneg _), Real.rpow_neg hc.le] at hi
  rw [matrixWeight, matrixWeight]
  have hcτ := Real.rpow_pos_of_pos hc τ
  calc
    _ = (2^s:ℝ)^τ * (((2^s:ℝ)^τ)⁻¹ * (matrixImageCard (2 • M):ℝ)^(-τ)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hcτ.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hi hcτ.le

private theorem doubledMoment_le {q s t : ℕ} [NeZero q] (τ : ℝ) (hτ : 0 ≤ τ) :
    (∑ M : Matrix (Fin s) (Fin t) (ZMod q), matrixWeight τ (2 • M)) ≤
      (2^s:ℝ)^τ * matrixMoment (ZMod q) s t τ := by
  unfold matrixMoment
  rw [mul_sum]
  exact sum_le_sum fun M _ => matrixWeight_double_le τ hτ M

private theorem pivotMoment_mono {R : Type*} [Fintype R] [CommRing R] {s t : ℕ}
    (τ B : ℝ) (hB : 0 ≤ B) (i : Fin (s+1)) (j : Fin (t+1))
    (h : ∀ M : Matrix (Fin (s+1)) (Fin (t+1)) R,
      matrixWeight τ (2 • M) ≤ B*matrixWeight τ M) :
    (∑ M : Matrix (Fin (s+1)) (Fin (t+1)) R,
      if IsUnit (M i j) then matrixWeight τ (2 • M) else 0) ≤
      B*((Fintype.card R:ℝ)^(s+t+1)*(Fintype.card R:ℝ)^(-τ)*matrixMoment R s t τ) := by
  classical
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_matrixWeight_unit_pivot_le (R := R) τ i j) hB)
  rw [mul_sum]
  refine sum_le_sum fun M _ => ?_
  by_cases he : IsUnit (M i j)
  · simpa only [if_pos he] using h M
  · simp only [if_neg he, mul_zero, le_refl]

private theorem doubledPivotMoment_le {q s t : ℕ} [NeZero q] (τ : ℝ) (hτ : 0 ≤ τ)
    (i : Fin (s+1)) (j : Fin (t+1)) :
    (∑ M : Matrix (Fin (s+1)) (Fin (t+1)) (ZMod q),
      if IsUnit (M i j) then matrixWeight τ (2 • M) else 0) ≤
       (2^(s+1):ℝ)^τ * ((q:ℝ)^(s+t+1)*(q:ℝ)^(-τ)*matrixMoment (ZMod q) s t τ) := by
  have h := pivotMoment_mono (R := ZMod q) τ ((2^(s+1):ℝ)^τ) (by positivity)
    i j (matrixWeight_double_le τ hτ)
  rw [ZMod.card] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro M _
  by_cases hU : IsUnit (M i j) <;> simp only [hU, if_true, if_false]

/-- Lemma 8.4. We write the two positive matrix dimensions as s+1 and t+1.
The denominator is the number of rectangular matrices modulo pᵐ. -/
theorem primePower_matrix_averages (s t : ℕ) (τ : ℝ) (hτ : (s:ℝ)+t+1 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (m : ℕ),
    let Q := p^m
    (∑ M : Matrix (Fin (s+1)) (Fin (t+1)) (ZMod Q), matrixWeight τ (2 • M)) /
      (Q:ℝ)^((s+1)*(t+1)) ≤ C*(Q:ℝ)^(-(((s+1)*(t+1):ℕ):ℝ)) ∧
    ∀ (i : Fin (s+1)) (j : Fin (t+1)),
      (∑ M : Matrix (Fin (s+1)) (Fin (t+1)) (ZMod Q),
        if IsUnit (M i j) then matrixWeight τ (2 • M) else 0) /
      (Q:ℝ)^((s+1)*(t+1)) ≤ C*(Q:ℝ)^(-(τ+(s:ℝ)*t)) := by
  classical
  obtain ⟨D,hD,hD'⟩ := matrixMoment_primePower_bounded (s+1) (t+1) τ (by push_cast; linarith)
  obtain ⟨E,hE,hE'⟩ := matrixMoment_primePower_bounded s t τ (by linarith)
  let B : ℝ := (2^(s+1):ℝ)^τ
  have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨B * max D E, mul_pos hB (hD.trans_le (le_max_left ..)), ?_⟩
  intro p hp m
  let Q := p^m
  have hp' : Nat.Prime p := Fact.out
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast pow_pos hp'.pos m
  have hn : 0 ≤ τ := by linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) t]
  constructor
  · have hs := (doubledMoment_le (q := Q) (s := s+1) (t := t+1) τ hn).trans
        (mul_le_mul_of_nonneg_left ((hD' p m).trans (le_max_left D E)) hB.le)
    calc
      _ ≤ (B*max D E)/(Q:ℝ)^((s+1)*(t+1)) := div_le_div_of_nonneg_right hs (by positivity)
      _ = _ := by rw [Real.rpow_neg hQ.le, Real.rpow_natCast, div_eq_mul_inv]
  · intro i j
    have hnon : 0 ≤ (Q:ℝ)^(s+t+1)*(Q:ℝ)^(-τ) := by positivity
    have hs := (doubledPivotMoment_le (q := Q) τ hn i j).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hE' p m).trans (le_max_right D E)) hnon) hB.le)
    have hscl : (Q:ℝ)^(s+t+1)*(Q:ℝ)^(-τ)/(Q:ℝ)^((s+1)*(t+1)) = (Q:ℝ)^(-(τ+(s:ℝ)*t)) := by
      rw [← Real.rpow_natCast (Q:ℝ) (s+t+1), ← Real.rpow_natCast (Q:ℝ) ((s+1)*(t+1)),
        ← Real.rpow_add hQ, ← Real.rpow_sub hQ]
      congr 1
      push_cast
      ring
    calc
      _ ≤ _ := div_le_div_of_nonneg_right hs (pow_nonneg hQ.le _)
      _ = B * max D E * ((Q:ℝ)^(s+t+1)*(Q:ℝ)^(-τ)/(Q:ℝ)^((s+1)*(t+1))) := by ring
      _ = _ := by rw [hscl]

end
end LottTheorems.Simplex
