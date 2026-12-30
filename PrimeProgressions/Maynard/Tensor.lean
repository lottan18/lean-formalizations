import PrimeGapsTheory.Variational.M016Asymp.IkTensorUpperBound

/-!
# A lower bound for the tensor weight on the half simplex

The squared one-dimensional weight has mass γ/K and normalized first
moment μ/K. Taking the product in n variables and integrating the affine
minorant of the simplex indicator leaves at least half of the full mass.
-/

open Finset MeasureTheory PrimeGaps
open PrimeGaps.M016Asymp.B1_IkTensorUpperBound.SimplexIntegralBound
open PrimeGaps.M016Asymp.A1_MuClosedForm
open scoped Classical
noncomputable section
namespace Progressions.Twins

private lemma tensor_moments {A T K : ℝ} (ha : 0 < A) (ht : 0 < T) (hk : 0 < K) :
    (∫ t : ℝ, (g A T (K * t)) ^ 2) = gamma A T / K ∧
    (∫ t : ℝ, t * (g A T (K * t)) ^ 2) = (mu A T / K) * (gamma A T / K) := by
  have hγ := gamma_pos A T ha ht
  have h₀ : (∫ t : ℝ, (g A T t) ^ 2) = gamma A T := by
    simp_rw [sq_g_eq_indicator]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      gamma, intervalIntegral.integral_of_le ht.le]
  have h₁ : (∫ t : ℝ, t * (g A T t) ^ 2) = mu A T * gamma A T := by
    have eq (t : ℝ) : t * (g A T t) ^ 2 = (Set.Icc 0 T).indicator
        (fun u => u * (M016Asymp.A0_GPositive.g A u)^2) t := by
      by_cases h : t ∈ Set.Icc 0 T <;> simp [g, h]
    simp_rw [eq]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      mu, intervalIntegral.integral_of_le ht.le]
    field_simp
  constructor
  · have e := Measure.integral_comp_mul_left (fun u => (g A T u)^2) K
    rw [abs_of_pos (inv_pos.mpr hk), smul_eq_mul, h₀] at e
    exact e.trans (div_eq_inv_mul _ _).symm
  · have e := Measure.integral_comp_mul_left (fun u => u * (g A T u)^2) K
    rw [abs_of_pos (inv_pos.mpr hk), smul_eq_mul, h₁] at e
    simp_rw [mul_assoc K, integral_const_mul] at e
    apply mul_left_cancel₀ hk.ne'
    exact e.trans (by field_simp)

private lemma tensor_coordinate {n : ℕ} (i : Fin n) {f : ℝ → ℝ} {b c : ℝ}
    (h₀ : (∫ t : ℝ, f t) = b) (h₁ : (∫ t : ℝ, t * f t) = c * b) :
    (∫ x : Fin n → ℝ, x i * ∏ j, f (x j)) = c * b^n := by
  let F (j : Fin n) (t : ℝ) := (if i = j then t else 1) * f t
  have hF (x : Fin n → ℝ) : x i * ∏ j, f (x j) = ∏ j, F j (x j) := by
    unfold F
    rw [prod_mul_distrib, Fintype.prod_ite_eq]
  have hI (j : Fin n) : (∫ t : ℝ, F j t) = (if i = j then c else 1) * b := by
    by_cases h : i = j <;> simp [F, h, h₀, h₁]
  simp_rw [hF]
  rw [integral_fintype_prod_volume_eq_prod F]
  simp_rw [hI, prod_mul_distrib]
  simp

private lemma half_simplex {n : ℕ} {F : (Fin n → ℝ) → ℝ} {B M c : ℝ}
    (hF : ∀ x, 0 ≤ F x) (hB : 0 < B) (h₀ : (∫ x, F x) = B)
    (h₁ : ∀ i, (∫ x, x i * F x) = c * B) (hc : n * c ≤ 1 / 4)
    (hsupp : ∀ x, F x ≠ 0 → ∀ i, x i ∈ Set.Icc 0 M) :
    B / 2 ≤ ∫ x in simplexPi n (1/2), F x := by
  have hI : Integrable F := by
    by_contra hi
    exact hB.ne ((integral_undef hi).symm.trans h₀)
  let X (i : Fin n) (x : Fin n → ℝ) := x i * F x
  have hX (i : Fin n) (_ : i ∈ univ) : Integrable (X i) := by
    apply (hI.const_mul M).mono'
      ((measurable_pi_apply i).aestronglyMeasurable.mul hI.aestronglyMeasurable)
    refine Filter.Eventually.of_forall fun x => ?_
    change ‖x i * F x‖ ≤ M * F x
    by_cases h : F x = 0
    · simp [h]
    · obtain ⟨hx,hy⟩ := hsupp x h i
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (hF x))]
      exact mul_le_mul_of_nonneg_right hy (hF x)
  have hminor :
      (fun x => F x - 2 * ∑ i, X i x) ≤ (simplexPi n (1/2)).indicator F := by
    intro x
    simp only [X, ← sum_mul]
    by_cases h : F x = 0
    · rw [h, mul_zero, mul_zero, sub_zero]
      exact Set.indicator_nonneg (fun x _ => hF x) _
    have hx (i : Fin n) : 0 ≤ x i := (hsupp x h i).1
    by_cases hm : x ∈ simplexPi n (1/2)
    · rw [Set.indicator_of_mem hm]
      exact sub_le_self _ (mul_nonneg (by norm_num)
        (mul_nonneg (sum_nonneg fun i _ => hx i) (hF x)))
    · rw [Set.indicator_of_notMem hm, sub_nonpos, ← mul_assoc]
      have hl : 1/2 < ∑ i, x i := lt_of_not_ge (fun hle => hm ⟨hx, hle⟩)
      exact le_mul_of_one_le_left (hF x) (by linarith)
  have hS := measurableSet_simplexPi n (1/2)
  have hle := integral_mono (hI.sub ((integrable_finsetSum univ hX).const_mul 2))
    (hI.indicator hS) hminor
  simp only [Pi.sub_apply] at hle
  rw [integral_indicator hS, integral_sub hI ((integrable_finsetSum univ hX).const_mul 2),
    h₀, integral_const_mul, integral_finsetSum univ hX] at hle
  simp only [X, h₁, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  apply le_trans _ hle
  linarith [mul_le_mul_of_nonneg_right hc hB.le]

/-- With n coordinates at scale n+1, the half simplex retains at least
half the tensor mass if the unscaled mean is at most a quarter. -/
theorem tensor_lower (n : ℕ) (hn : 1 ≤ n) {A T : ℝ} (ha : 0 < A) (ht : 0 < T)
    (hm : mu A T ≤ 1/4) :
    (gamma A T / ((n+1 : ℕ) : ℝ))^n / 2 ≤
      ∫ x in simplexPi n (1/2), ∏ i, (g A T (((n+1 : ℕ) : ℝ) * x i))^2 := by
  let K := ((n+1 : ℕ) : ℝ)
  have hk : 0 < K := Nat.cast_pos.mpr (by omega)
  have hb := div_pos (gamma_pos A T ha ht) hk
  obtain ⟨h₀,h₁⟩ := tensor_moments ha ht hk
  refine half_simplex (M := T / K) (c := mu A T / K)
    (fun x => prod_nonneg fun _ _ => sq_nonneg _) (pow_pos hb n) ?_
    (fun i => tensor_coordinate i h₀ h₁) ?_ ?_
  · rw [integral_fintype_prod_volume_eq_pow (ι := Fin n) (fun t => (g A T (K * t))^2),
      Fintype.card_fin, h₀]
  · rw [← mul_div_assoc, div_le_iff₀ hk]
    have hv : K = n + (1 : ℝ) := by simp [K]
    linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)]
  · intro x hx i
    have hi : K * x i ∈ Set.Icc (0 : ℝ) T := by
      by_contra h
      exact hx (prod_eq_zero (mem_univ i) (by change (g A T (K * x i)) ^ 2 = 0; simp [g, h]))
    refine ⟨(mul_nonneg_iff_of_pos_left hk).mp hi.1, (le_div_iff₀ hk).mpr ?_⟩
    rw [mul_comm]
    exact hi.2

end Progressions.Twins
