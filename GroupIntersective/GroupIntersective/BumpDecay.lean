import GroupIntersective.BumpTransform

/-! Lemma 8.1 on the scale used in §8. Every interval average
with k+17 ≤ √(|t|/2) saves at least a factor exp(−1). -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped ContDiff Topology FourierTransform
namespace GroupIntersective
namespace Cutoff

theorem step_exp (k : ℕ) (t : ℝ) (h : (k:ℝ)+17 ≤ √(|t|/2)) :
    exp 1 * ‖𝓕 (cweight k) t‖ ≤ ‖𝓕 (cweight (k+1)) t‖ := by
  have ht : ((k:ℝ)+17)^2 ≤ |t|/2 :=
    (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr h |>.trans_eq
      (Real.sq_sqrt (by positivity))
  have hprod : ((k:ℝ)+16)*(k+17) ≤ |t|/2 := by
    nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]
  have hmul : ((k:ℝ)+16)*(k+17) * exp 1 ≤ 2*π*|t| := by
    refine (mul_le_mul hprod Real.exp_one_lt_three.le (by positivity) (by positivity)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg t)]
  apply le_of_mul_le_mul_left _ (show 0 < ((k:ℝ)+16)*(k+17) by positivity)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans (cw_ft_step k t)

theorem iter_exp (n : ℕ) (t : ℝ) (h : (n:ℝ)+17 ≤ √(|t|/2)) :
    exp n * ‖𝓕 (cweight 0) t‖ ≤ ‖𝓕 (cweight n) t‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have h' : (n:ℝ)+17 ≤ √(|t|/2) := by linarith
    rw [Nat.cast_succ,add_comm,exp_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih h') (exp_pos _).le).trans (step_exp n t h')

theorem decay (t : ℝ) :
    ‖transform (weight 0) t‖ ≤ exp 18 * exp (-√(|t|/2)) := by
  rw [transform_eq, ← exp_add]
  change ‖𝓕 (cweight 0) t‖ ≤ _
  let z := √(|t|/2)
  by_cases h : z < 18
  · exact (cw_ft_le_one 0 t).trans (Real.one_le_exp_iff.mpr (by change 0 ≤ 18 + -z; linarith))
  let n := ⌊z⌋₊ - 17
  have h17 : 17 ≤ ⌊z⌋₊ := Nat.le_floor (by push_cast;linarith)
  have hn : (n:ℝ)+17 = (⌊z⌋₊:ℝ) := by
    unfold n
    rw [Nat.cast_sub h17]
    push_cast
    ring
  have h₁ : (n:ℝ)+17 ≤ z := hn.trans_le (Nat.floor_le (by linarith))
  have h₂ : -(n:ℝ) ≤ 18 + -z := by linarith [Nat.lt_floor_add_one z]
  refine le_trans ?_ (Real.exp_le_exp.mpr h₂)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact (iter_exp n t h₁).trans (cw_ft_le_one n t)

end Cutoff

theorem lemma_8_1 : Lemma_8_1 :=
  ⟨Cutoff.weight 0, Cutoff.weight_smooth 0, Cutoff.weight_range 0,
    Cutoff.weight_support 0, Cutoff.weight_lower 0, exp 18, exp_pos _, Cutoff.decay⟩

end GroupIntersective
