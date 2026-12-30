import LottTheorems.Simplex.ArithmeticLevel
import LottTheorems.Simplex.ArithmeticMoment
import Mathlib.Tactic.Choose

/-! # The matrix moment recursion of Lemma 8.4 -/

namespace LottTheorems.Simplex
open Matrix Finset
open scoped Classical
noncomputable section

private theorem sum_matrixWeight_nonunit (p m s t : ℕ) [Fact p.Prime] (τ : ℝ) :
    (∑ M : Matrix (Fin s) (Fin t) (ZMod (p^m*p)),
      if ∀ i j, ¬ IsUnit (M i j) then matrixWeight τ M else 0) =
      matrixMoment (ZMod (p^m)) s t τ := by
  classical
  rw [← Finset.sum_filter]
  symm
  unfold matrixMoment
  apply Finset.sum_bij (fun M _ => M.map (scaleResidue p (p^m)))
  · intro M _
    refine mem_filter.mpr ⟨mem_univ _,fun i j => ?_⟩
    exact (mem_range_scaleResidue_iff_nonunit p m _).mp ⟨M i j, rfl⟩
  · intro M _ M' _ h
    ext i j
    exact scaleResidue_injective p (p^m) (congrFun (congrFun h i) j)
  · intro M hM
    have h (i j) := (mem_range_scaleResidue_iff_nonunit p m (M i j)).mpr ((mem_filter.mp hM).2 i j)
    choose f hf using h
    exact ⟨f,mem_univ _,Matrix.ext (fun i j => hf i j)⟩
  · intro M _
    simp only [matrixWeight, matrixImageCard_scaleResidue]

private theorem weight_le_nonunit_add_unit {R : Type*} [Fintype R] [CommRing R] {s t : ℕ}
    (M : Matrix (Fin s) (Fin t) R) (τ : ℝ) :
    matrixWeight τ M ≤ (if ∀ i j, ¬ IsUnit (M i j) then matrixWeight τ M else 0) +
      ∑ i, ∑ j, if IsUnit (M i j) then matrixWeight τ M else 0 := by
  classical
  have hg (i j) : 0 ≤ (if IsUnit (M i j) then matrixWeight τ M else 0) := by
    split
    · exact matrixWeight_nonneg _ _
    · exact le_rfl
  by_cases h : ∀ i j, ¬ IsUnit (M i j)
  · simp [h]
  · rw [if_neg h, zero_add]
    push Not at h
    obtain ⟨i,j,hij⟩ := h
    calc
      _ = (if IsUnit (M i j) then matrixWeight τ M else 0) := (if_pos hij).symm
      _ ≤ ∑ j', if IsUnit (M i j') then matrixWeight τ M else 0 :=
        single_le_sum (fun j' _ => hg i j') (mem_univ j)
      _ ≤ _ := single_le_sum (fun i' _ => sum_nonneg fun j' _ => hg i' j') (mem_univ i)

private theorem matrixMoment_le_pivot_sum (R : Type*) [Fintype R] [CommRing R] (s t : ℕ) (τ : ℝ) :
    matrixMoment R (s+1) (t+1) τ ≤
      (∑ M : Matrix (Fin (s+1)) (Fin (t+1)) R,
        if ∀ i j, ¬ IsUnit (M i j) then matrixWeight τ M else 0) +
      (((s+1:ℕ):ℝ)*((t+1:ℕ):ℝ))*(Fintype.card R:ℝ)^(s+t+1) *
        (Fintype.card R:ℝ)^(-τ) * matrixMoment R s t τ := by
  classical
  let n (M : Matrix (Fin (s+1)) (Fin (t+1)) R) :=
    if ∀ i j, ¬ IsUnit (M i j) then matrixWeight τ M else 0
  let u (M : Matrix (Fin (s+1)) (Fin (t+1)) R) (i : Fin (s+1)) (j : Fin (t+1)) :=
    if IsUnit (M i j) then matrixWeight τ M else 0
  let B := (Fintype.card R:ℝ)^(s+t+1) * (Fintype.card R:ℝ)^(-τ) * matrixMoment R s t τ
  have h₁ : matrixMoment R (s+1) (t+1) τ ≤ ∑ M, (n M + ∑ i, ∑ j, u M i j) :=
    Finset.sum_le_sum fun M _ => weight_le_nonunit_add_unit M τ
  have h₂ : (∑ M, ∑ i, ∑ j, u M i j) = ∑ i, ∑ j, ∑ M, u M i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  have h₃ : (∑ i, ∑ j, ∑ M, u M i j) ≤ ∑ _i : Fin (s+1), ∑ _j : Fin (t+1), B :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sum_matrixWeight_unit_pivot_le (R := R) τ i j
  rw [Finset.sum_add_distrib, h₂] at h₁
  apply h₁.trans
  refine add_le_add le_rfl (h₃.trans_eq ?_)
  simp [B]
  ring

/-- Separate matrices divisible by p and sum over possible positions of a unit pivot. -/
theorem matrixMoment_primePower_step (p m s t : ℕ) [Fact p.Prime] (τ : ℝ) :
    matrixMoment (ZMod (p^(m+1))) (s+1) (t+1) τ ≤
      matrixMoment (ZMod (p^m)) (s+1) (t+1) τ +
      (((s+1:ℕ):ℝ)*((t+1:ℕ):ℝ))*((p^(m+1):ℕ):ℝ)^(s+t+1) *
        ((p^(m+1):ℕ):ℝ)^(-τ) * matrixMoment (ZMod (p^(m+1))) s t τ := by
  have h := matrixMoment_le_pivot_sum (ZMod (p^m*p)) s t τ
  rw [sum_matrixWeight_nonunit p m, ZMod.card] at h
  exact h

end
end LottTheorems.Simplex
