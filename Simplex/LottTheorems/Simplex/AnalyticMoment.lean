import LottTheorems.Simplex.CutNumerator
import LottTheorems.Simplex.CutMoment
import LottTheorems.Simplex.AnalyticMomentScale
import LottTheorems.Simplex.CutHS
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The full cut moment on the edge torus

The first inequality in (7.5) is fractional Hölder on the crossing coordinates.
The frequencies are multiplied by −2 and reordered into a rectangular matrix.
The moment on each rectangle is bounded using the spectral trace count of §6.4.
-/

namespace LottTheorems.Simplex
noncomputable section

open MeasureTheory Finset UnitAddTorus
open scoped Classical ENNReal Matrix.Norms.L2Operator

private instance circleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle by
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := 1)]
  infer_instance

/-- The crossing edges of a balanced cut, indexed by the two sides of
its rectangular matrix. -/
def cutRectIndices {K : ℕ} (C : BalancedCut K) :
    (Fin (K/2) × Fin (K-K/2)) ≃ ↥(cutCoordinates C) := by
  let es := (Finset.equivFinOfCardEq (cutSide_card C)).symm
  let et := (Finset.equivFinOfCardEq (s := (cutSide C)ᶜ)
    (by simp [Finset.card_compl, cutSide_card] : ((cutSide C)ᶜ).card = K-K/2)).symm
  exact (es.prodCongr et).trans (cutMatrixEdgeEquiv C)

/-- Reordering crossing edges followed by the phase multiplication −2. -/
def cutRectFrequency {K : ℕ} (C : BalancedCut K) (z : UnitAddTorus ↥(cutCoordinates C)) :
    UnitAddTorus (Fin (K/2) × Fin (K-K/2)) :=
  (-2 : ℤ) • (MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) (cutRectIndices C).symm z)

theorem measurePreserving_cutRectFrequency {K : ℕ} (C : BalancedCut K) :
    MeasurePreserving (cutRectFrequency C) volume volume :=
  Measure.MeasurePreserving.zsmul volume (by norm_num : (-2 : ℤ) ≠ 0)
    (volume_measurePreserving_piCongrLeft (fun _ ↦ UnitAddCircle) (cutRectIndices C).symm)

/-- The normalized rectangular cut factor raised to the moment exponent
2(K+2). The denominator is P^(K(K+2)) since the two sides have K vertices in total. -/
def cutRectMoment (P K : ℕ) (z : UnitAddTorus (Fin (K/2) × Fin (K-K/2))) : ℝ :=
  (cutOpNorm (torusCutKernel P z))^(2*(K+2)) / (P : ℝ)^(K*(K+2))

theorem cutRectMoment_eq_norm_pow (P K : ℕ) (z : UnitAddTorus (Fin (K/2) × Fin (K-K/2))) :
    cutRectMoment P K z = (normalizedTorusCutNorm P z)^(2*(K+2)) := by
  have hst : K/2+(K-K/2)=K := by omega
  have he : (Real.sqrt ((P:ℝ)^K))^(2*(K+2)) = (P:ℝ)^(K*(K+2)) := by
    rw [pow_mul, Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg P) K), ← pow_mul]
  simp only [cutRectMoment,normalizedTorusCutNorm,div_pow,hst,he]

/-- The concrete normalized cut norm on the whole, unordered edge torus. -/
def analyticCutNorm (P : ℕ) {K : ℕ} (C : BalancedCut K)
    (β : UnitAddTorus (UnorderedSimplexEdge K)) : ℝ :=
  normalizedTorusCutNorm P (cutRectFrequency C (fun e ↦ β e.val))

theorem analyticCutNorm_nonneg (P : ℕ) {K : ℕ} (C : BalancedCut K)
    (β : UnitAddTorus (UnorderedSimplexEdge K)) : 0 ≤ analyticCutNorm P C β :=
  div_nonneg (cutOpNorm_nonneg _) (Real.sqrt_nonneg _)

/-- Normalization places the genuine cut norm in [0,1] on the entire torus. -/
theorem analyticCutNorm_le_one (P : ℕ) [NeZero P] {K : ℕ} (C : BalancedCut K)
    (β : UnitAddTorus (UnorderedSimplexEdge K)) : analyticCutNorm P C β ≤ 1 := by
  let θ := cutRectFrequency C (fun e ↦ β e.val)
  have h := cutOpNorm_le_sqrt_card (torusCutKernel P θ) (fun x y ↦ by
    simp only [torusCutKernel, UnitAddTorus.mFourier, fourier_apply, ContinuousMap.coe_mk,
      norm_prod, Circle.norm_coe, Finset.prod_const_one])
  have hp : (0:ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  apply (div_le_one (Real.sqrt_pos.mpr (pow_pos hp _))).mpr
  simpa [Fintype.card_fun, pow_add] using h

private theorem continuous_cutRectMoment (P K : ℕ) : Continuous (cutRectMoment P K) := by
  have h : Continuous (torusCutKernel P (s := K/2) (t := K-K/2)) :=
    continuous_matrix fun x y ↦ (mFourier _).continuous
  exact ((continuous_cutOpNorm.comp h).pow _).div_const _

/-- The full weighted cut moment is controlled by the concrete finite count
of orthogonal integer matrices in Lemma B.1. No rectangular-moment assumption
is taken: the trace expansion gives the cardinal bound on the right. -/
theorem full_cut_moment_le_matrix_count (P K : ℕ) [NeZero P] (hK : 2 ≤ K) :
    (∫⁻ β : UnitAddTorus (UnorderedSimplexEdge K),
      ∏ C : BalancedCut K, (ENNReal.ofReal (cutRectMoment P K
        (cutRectFrequency C (fun e ↦ β e.val)))) ^ (balancedCutWeight K)) ≤
      ∏ _C : BalancedCut K, (ENNReal.ofReal
        (((P : ℝ)^(K/2+(K-K/2)) * (orthogonalMatrixPairs (K/2) (K-K/2) (K+1) P).card) /
          (P : ℝ)^(K*(K+2)))) ^ (balancedCutWeight K) := by
  let f (C : BalancedCut K) (z : UnitAddTorus ↥(cutCoordinates C)) :=
    ENNReal.ofReal (cutRectMoment P K (cutRectFrequency C z))
  have hmeas : Measurable (fun θ ↦ ENNReal.ofReal (cutRectMoment P K θ)) :=
    ENNReal.measurable_ofReal.comp (continuous_cutRectMoment P K).measurable
  have hF := product_finner_local (fun _ : UnorderedSimplexEdge K ↦ (volume : Measure UnitAddCircle))
    univ cutCoordinates (fun _ ↦ balancedCutWeight K) (fun _ _ ↦ (balancedCutWeight_pos hK).le)
    (balancedCut_weight_sum_at_edge hK) f
    (fun C _ ↦ hmeas.comp (measurePreserving_cutRectFrequency C).measurable)
  refine hF.trans (Finset.prod_le_prod' fun C _ ↦ ENNReal.rpow_le_rpow ?_ (balancedCutWeight_pos hK).le)
  change (∫⁻ z, ENNReal.ofReal (cutRectMoment P K (cutRectFrequency C z))) ≤ _
  rw [(measurePreserving_cutRectFrequency C).lintegral_comp hmeas]
  have hi : Integrable (cutRectMoment P K) volume := integrableOn_univ.mp ((continuous_cutRectMoment P K).continuousOn.integrableOn_compact isCompact_univ)
  have hn (z) : 0 ≤ cutRectMoment P K z :=
    div_nonneg (pow_nonneg (cutOpNorm_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
  apply ENNReal.ofReal_le_ofReal
  unfold cutRectMoment
  rw [integral_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  exact rectangular_cut_moment_le_matrix_count P (K/2) (K-K/2) (K+1)

/-- Equation (7.5) with the uniform constant from B.1 carried explicitly. -/
theorem full_cut_moment_of_matrix_bound (P K : ℕ) [NeZero P] (hK : 2 ≤ K)
    (A : ℝ) (hA : 0 ≤ A)
    (hcount : ((orthogonalMatrixPairs (K/2) (K-K/2) (K+1) P).card : ℝ) ≤
      A*(P:ℝ)^((K+1)*K-2*(K/2)*(K-K/2))) :
    (∫⁻ β : UnitAddTorus (UnorderedSimplexEdge K),
      ∏ C : BalancedCut K, (ENNReal.ofReal (cutRectMoment P K
        (cutRectFrequency C (fun e ↦ β e.val)))) ^ (balancedCutWeight K)) ≤
      ENNReal.ofReal ((∏ _C : BalancedCut K, A^(balancedCutWeight K)) *
        (P:ℝ)^(-(2*(K.choose 2:ℝ)))) := by
  let s := K/2
  let t := K-K/2
  have hst : s+t=K := by dsimp [s,t]; omega
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hw := (balancedCutWeight_pos hK).le
  have hc := rectangular_moment_power (s := s) (t := t) hp (by simpa [hst] using hcount)
  let S : ℝ := (P:ℝ)^(-(2*((s:ℝ)*t)))
  have hS : 0 ≤ S := Real.rpow_nonneg hp.le _
  have hS' : S = ((P:ℝ)^(2*s*t))⁻¹ := by
    dsimp [S]
    rw [Real.rpow_neg hp.le, ← Real.rpow_natCast]
    congr 2
    push_cast
    ring
  have hstep : ((P:ℝ)^(s+t) * (orthogonalMatrixPairs s t (K+1) P).card) / (P:ℝ)^(K*(K+2)) ≤ A*S := by
    rw [hS', ← div_eq_mul_inv]
    simpa only [hst] using hc
  calc
    _ ≤ _ := full_cut_moment_le_matrix_count P K hK
    _ ≤ ∏ _C : BalancedCut K, (ENNReal.ofReal (A*S))^(balancedCutWeight K) :=
      Finset.prod_le_prod' (fun _ _ ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hstep) hw)
    _ = ENNReal.ofReal (∏ _C : BalancedCut K, (A*S)^(balancedCutWeight K)) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (mul_nonneg hA hS) _)]
      simp only [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA hS) hw]
    _ = _ := by
      rw [Real.mul_rpow hA hS, Finset.prod_mul_distrib, show
        (∏ _C : BalancedCut K, S^(balancedCutWeight K)) = (P:ℝ)^(-(2*(K.choose 2 : ℝ))) from
        balanced_moment_scale hK hp]

end
end LottTheorems.Simplex
