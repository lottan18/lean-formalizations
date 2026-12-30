import PrimeGapsTheory.Variational.M016Asymp.IkTensorUpperBound
import PrimeGapsTheory.Variational.MkVerified

open MeasureTheory Finset PrimeGaps EuclideanSpace
open PrimeGaps.M016Asymp PrimeGaps.M016Asymp.B1_IkTensorUpperBound.SimplexIntegralBound
open scoped PrimeGaps
noncomputable section
namespace Progressions.Twins

def tensorF (k : ℕ) (A T : ℝ) (x : EuclideanSpace ℝ (Fin k)) :=
  ∏ i, g A T ((k:ℝ) * x i)

private lemma prod_g_bound {A T : ℝ} (ha : 0 < A) (k : ℕ) (x : Fin k → ℝ) :
    ‖∏ i, g A T (x i)‖ ≤ 1 := by
  rw [norm_prod]
  apply prod_le_one (fun i _ => norm_nonneg _)
  intro i _
  obtain ⟨h0,h1⟩ := g_mem_unitInterval A T ha (x i)
  rw [Real.norm_eq_abs,abs_of_nonneg h0]
  exact h1

lemma tensor_mem (k : ℕ) {A T : ℝ} (ha : 0 < A) :
    MemLp (tensorF k A T) 2 (volume.restrict (𝓡 k)) := by
  have : IsFiniteMeasure (volume.restrict (𝓡 k)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (isCompact_scaledStdSimplex (k := k) (s := 1)).measure_lt_top
  have hm : Measurable (tensorF k A T) := by
    apply Finset.measurable_prod
    intro i _
    apply (measurable_g A T).comp
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin k) => (k:ℝ) * x i) := by fun_prop
    exact hc.measurable
  exact MemLp.of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => prod_g_bound ha k (fun i => (k:ℝ) * x i))

abbrev tensorLp (k : ℕ) {A T : ℝ} (ha : 0 < A) :=
  (tensor_mem k (T := T) ha).toLp (tensorF k A T)

private lemma to_simplexPi (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    (∫ x in 𝓡 n, f x.ofLp) = ∫ x in simplexPi n 1, f x := by
  let φ := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hp : 𝓡 n = φ ⁻¹' simplexPi n 1 := by
    ext x
    rw [mem_scaledStdSimplex_iff]
    rfl
  rw [hp]
  exact (volume_preserving_symm_measurableEquiv_toLp (Fin n)).setIntegral_preimage_emb
    φ.measurableEmbedding f _

lemma tensor_norm (k : ℕ) {A T : ℝ} (ha : 0 < A) :
    ‖tensorLp k (T := T) ha‖^2 = I k A T := by
  rw [tensorLp,I_toLp_eq,I]
  simp only [tensorF,← prod_pow]
  exact to_simplexPi k (fun x => ∏ i, (g A T ((k:ℝ) * x i))^2)

private def marginal (A T K u : ℝ) := ∫ s in Set.Icc 0 u, g A T (K * s)

private lemma marginal_mono {A T K : ℝ} (ha : 0 < A) :
    Monotone (marginal A T K) := by
  intro u v huv
  have hm : Measurable (fun s : ℝ => g A T (K * s)) :=
    (measurable_g A T).comp (measurable_const.mul measurable_id)
  have hi : IntegrableOn (fun s : ℝ => g A T (K * s)) (Set.Icc 0 v) := by
    apply IntegrableOn.of_bound isCompact_Icc.measure_lt_top hm.aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro s
    obtain ⟨h0,h1⟩ := g_mem_unitInterval A T ha (K*s)
    rw [Real.norm_eq_abs,abs_of_nonneg h0]
    exact h1
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun s =>
    (g_mem_unitInterval A T ha (K*s)).1) (Filter.Eventually.of_forall fun _ hx =>
      ⟨hx.1,hx.2.trans huv⟩)

private lemma marginal_full {A T K u : ℝ} (ha : 0 < A) (ht : 0 < T) (hk : 0 < K)
    (hu : T ≤ K * u) :
    marginal A T K u = (Real.log (1+A*T)/A) / K := by
  have hu0 : 0 ≤ u := by nlinarith
  have he : Set.Ioc 0 (K*u) ∩ Set.Icc 0 T = Set.Ioc 0 T := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Icc]
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,h.2.trans hu⟩,h.1.le,h.2⟩⟩
  rw [marginal, integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu0,
    intervalIntegral.integral_comp_mul_left _ hk.ne',mul_zero,
    intervalIntegral.integral_of_le (ht.le.trans hu),smul_eq_mul,
    ← A1_MuClosedForm.integral_g_aux A T ha ht,intervalIntegral.integral_of_le ht.le,
    div_eq_inv_mul]
  unfold g
  rw [setIntegral_indicator measurableSet_Icc,he]


private def marginalSquare (n : ℕ) (A T K : ℝ) (x : Fin n → ℝ) :=
  (marginal A T K (1 - ∑ i, x i))^2 * ∏ i, (g A T (K * x i))^2

private lemma marginalSquare_nonneg (n : ℕ) (A T K : ℝ) (x : Fin n → ℝ) :
    0 ≤ marginalSquare n A T K x :=
  mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => sq_nonneg _)

private lemma marginalSquare_integrable (n : ℕ) {A T K : ℝ} (ha : 0 < A) :
    IntegrableOn (marginalSquare n A T K) (simplexPi n 1) := by
  have hs : volume (simplexPi n 1) < ⊤ := by
    rw [simplexPi_volume n 1 zero_le_one]
    exact ENNReal.ofReal_lt_top
  have hu : Measurable (fun x : Fin n → ℝ => 1 - ∑ i, x i) :=
    measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have hm : Measurable (marginalSquare n A T K) := by
    apply Measurable.mul
    · exact ((marginal_mono (T := T) (K := K) ha).measurable.comp hu).pow_const 2
    apply Finset.measurable_prod
    intro i _
    have hx : Measurable (fun x : Fin n → ℝ => x i) := measurable_pi_apply i
    exact ((measurable_g A T).comp (hx.const_mul K)).pow_const 2
  apply IntegrableOn.of_bound hs hm.aestronglyMeasurable ((marginal A T K 1)^2)
  filter_upwards [ae_restrict_mem (measurableSet_simplexPi n 1)] with x hx
  have hsum : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => hx.1 i
  have h0 : 0 ≤ marginal A T K (1-∑ i, x i) :=
    setIntegral_nonneg measurableSet_Icc fun s _ => (g_mem_unitInterval A T ha (K*s)).1
  have h1 : marginal A T K (1-∑ i, x i) ≤ marginal A T K 1 :=
    marginal_mono ha (sub_le_self 1 hsum)
  rw [marginalSquare,norm_mul,norm_pow,prod_pow,norm_pow,Real.norm_of_nonneg h0]
  exact (mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (prod_g_bound ha n (fun i => K * x i)))).trans
      (pow_le_pow_left₀ h0 h1 _)

private lemma tensor_insert (n : ℕ) (A T : ℝ) (m : Fin (n+1))
    (s : ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    tensorF (n+1) A T (insertLp m s t) =
      g A T (((n+1:ℕ):ℝ)*s) * ∏ i, g A T (((n+1:ℕ):ℝ)*t i) := by
  rw [tensorF,Fin.prod_univ_succAbove _ m]
  simp only [insertLp_apply_same,insertLp_apply_succAbove]

private lemma tensor_J_eq (n : ℕ) {A T : ℝ} (ha : 0 < A) (m : Fin (n+1)) :
    PrimeGaps.J m (tensorLp (n+1) (T := T) ha) =
      ∫ x in simplexPi n 1, marginalSquare n A T (n+1:ℕ) x := by
  rw [tensorLp,J_toLp_eq_iterated,← to_simplexPi]
  apply setIntegral_congr_fun isClosed_scaledStdSimplex.measurableSet
  intro t _
  simp only [tensor_insert,integral_mul_const,mul_pow,marginalSquare,marginal,prod_pow]
  rfl

theorem tensor_J (n : ℕ) (hn : 1 ≤ n) {A T : ℝ} (ha : 0 < A) (ht : 0 < T)
    (hT : 2*T ≤ ((n+1:ℕ):ℝ)) (m : Fin (n+1)) :
    ((Real.log (1+A*T)/A) / ((n+1:ℕ):ℝ))^2 *
      (∫ x in PrimeGaps.simplexPi n (1/2), ∏ i, (g A T (((n+1:ℕ):ℝ)*x i))^2) ≤
      PrimeGaps.J m (tensorLp (n+1) (T := T) ha) := by
  let K := ((n+1:ℕ):ℝ)
  have hk : 0 < K := Nat.cast_pos.mpr (by omega)
  have hs : simplexPi n (1/2) ⊆ simplexPi n 1 := fun x hx =>
    ⟨hx.1,hx.2.trans (by norm_num)⟩
  rw [tensor_J_eq,← integral_const_mul]
  apply le_trans (b := ∫ x in simplexPi n (1/2), marginalSquare n A T K x)
  · apply le_of_eq
    apply setIntegral_congr_fun (measurableSet_simplexPi _ _)
    intro x hx
    have hu : T ≤ K * (1-∑ i, x i) := by
      change 2*T ≤ K at hT
      linarith [mul_le_mul_of_nonneg_left hx.2 hk.le]
    rw [marginalSquare,marginal_full ha ht hk hu]
  exact setIntegral_mono_set (marginalSquare_integrable n ha)
    (Filter.Eventually.of_forall (marginalSquare_nonneg n A T K))
    (Filter.Eventually.of_forall fun _ hx => hs hx)

end Progressions.Twins
