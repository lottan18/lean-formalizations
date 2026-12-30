import LottTheorems.Simplex.CutNumerator
import LottTheorems.Simplex.ArithmeticEstimate
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Data.ENNReal.BigOperators

/-! # Uniform matrix moments of the pinned cut factors in Lemma 8.5 -/

namespace LottTheorems.Simplex
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Finset Matrix

/-- The product of the uniform counting probabilities gives the normalized
sum on all coordinate vectors. -/
theorem lintegral_uniform_coordinates {ι R : Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [Nonempty R]
    [MeasurableSpace R] [MeasurableSingletonClass R] (f : (ι → R) → ℝ≥0∞) :
    (∫⁻ z, f z ∂Measure.pi (fun _ : ι => (PMF.uniformOfFintype R).toMeasure)) =
      (∑ z, f z) / (Fintype.card R : ℝ≥0∞)^(Fintype.card ι) := by
  classical
  rw [lintegral_fintype]
  simp only [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, ENNReal.inv_pow, div_eq_mul_inv,
    Finset.sum_mul]

private def cutMatrixEquiv {K : ℕ} (C : BalancedCut K) (R : Type*) :
    (↥(cutCoordinates C) → R) ≃ Matrix ↥(cutSide C) ↥((cutSide C)ᶜ) R where
  toFun z i j := z (cutMatrixEdge C i j)
  invFun M x := M ((cutMatrixEdgeEquiv C).symm x).1 ((cutMatrixEdgeEquiv C).symm x).2
  left_inv z := by
    funext x
    exact congrArg z ((cutMatrixEdgeEquiv C).apply_symm_apply x)
  right_inv M := by
    ext i j
    change M ((cutMatrixEdgeEquiv C).symm (cutMatrixEdgeEquiv C (i,j))).1
       ((cutMatrixEdgeEquiv C).symm (cutMatrixEdgeEquiv C (i,j))).2 = M i j
    rw [Equiv.symm_apply_apply]

private theorem cutMatrixEquiv_double {K : ℕ} {R : Type*} [Semiring R] (C : BalancedCut K)
    (z : ↥(cutCoordinates C) → R) :
    doubledCutMatrix C z = 2 • cutMatrixEquiv C R z := by
  ext i j
  change 2*z (cutMatrixEdge C i j) = 2 • z (cutMatrixEdge C i j)
  simp [two_smul,two_mul]

set_option maxHeartbeats 1800000 in
private theorem cutMoment_transport {K s t : ℕ} (C : BalancedCut K) {R : Type*}
    [Fintype R] [CommRing R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (eS : ↥(cutSide C) ≃ Fin s) (eT : ↥((cutSide C)ᶜ) ≃ Fin t)
    (i : cutSide C) (j : ↥((cutSide C)ᶜ)) (w : R → ℕ → ℝ≥0∞) :
    (∫⁻ z, w (z (cutMatrixEdge C i j)) (matrixImageCard (doubledCutMatrix C z))
      ∂Measure.pi (fun _ : cutCoordinates C => (PMF.uniformOfFintype R).toMeasure)) =
      (∑ M : Matrix (Fin s) (Fin t) R, w (M (eS i) (eT j)) (matrixImageCard (2 • M))) /
        (Fintype.card R : ℝ≥0∞)^(s*t) := by
  rw [lintegral_uniform_coordinates]
  have hc : Fintype.card (cutCoordinates C) = s*t := by
    rw [← Fintype.card_congr (cutMatrixEdgeEquiv C), Fintype.card_prod,
      Fintype.card_congr eS, Fintype.card_congr eT, Fintype.card_fin, Fintype.card_fin]
  rw [hc]
  congr 1
  refine Fintype.sum_equiv ((cutMatrixEquiv C R).trans (Matrix.reindex eS eT))
    (fun z => w (z (cutMatrixEdge C i j)) (matrixImageCard (doubledCutMatrix C z)))
    (fun M => w (M (eS i) (eT j)) (matrixImageCard (2 • M))) ?_
  intro z
  rw [cutMatrixEquiv_double, Equiv.trans_apply]
  have hh : 2 • Matrix.reindex eS eT (cutMatrixEquiv C R z) =
      Matrix.reindex eS eT (2 • cutMatrixEquiv C R z) := rfl
  rw [hh, matrixImageCard_reindex]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

private theorem ofReal_matrixWeight {s t : ℕ} {R : Type*} [Fintype R] [CommRing R] (τ : ℝ)
    (M : Matrix (Fin s) (Fin t) R) :
    ENNReal.ofReal (matrixWeight τ M) = (matrixImageCard M : ℝ≥0∞)^(-τ) := by
  have hp : 0 < (matrixImageCard M : ℝ) := by exact_mod_cast matrixImageCard_pos M
  rw [matrixWeight, ← ENNReal.ofReal_rpow_of_pos hp, ENNReal.ofReal_natCast]

/-- Select the unit-pinned or the unrestricted matrix moment according
to whether the distinguished edge crosses the cut. -/
theorem pinnedCutFactor_primePower_bound (s t : ℕ) (τ : ℝ) (hτ : (s:ℝ)+t+1 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {K : ℕ} (C : BalancedCut K)
      (eS : ↥(cutSide C) ≃ Fin (s+1)) (eT : ↥((cutSide C)ᶜ) ≃ Fin (t+1))
      (e : UnorderedSimplexEdge K) (p : ℕ) [Fact p.Prime] (m : ℕ),
      let Q := p^m
      ∀ [MeasurableSpace (ZMod Q)] [MeasurableSingletonClass (ZMod Q)],
      (∫⁻ z, pinnedCutFactor τ e C z ∂Measure.pi (fun _ : cutCoordinates C =>
        (PMF.uniformOfFintype (ZMod Q)).toMeasure)) ≤ ENNReal.ofReal D * (Q:ℝ≥0∞)^
          (if e ∈ cutCoordinates C then -(τ+(s:ℝ)*t) else -(((s+1)*(t+1):ℕ):ℝ)) := by
  classical
  obtain ⟨D,hD,h⟩ := primePower_matrix_averages s t τ hτ
  refine ⟨D,hD,?_⟩
  intro K C eS eT e p hp m Q _ _
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos m
  let T := Matrix (Fin (s+1)) (Fin (t+1)) (ZMod Q)
  let g (i : Fin (s+1)) (j : Fin (t+1)) (M : T) :=
    if IsUnit (M i j) then matrixWeight τ (2 • M) else 0
  have hg (i j) (M : T) : 0 ≤ g i j M := by
    dsimp [g]
    split
    · exact matrixWeight_nonneg _ _
    · exact le_rfl
  have hcast (v : T → ℝ) (hv : ∀ M, 0 ≤ v M) (b : ℝ)
      (H : (∑ M, v M)/(Q:ℝ)^((s+1)*(t+1)) ≤ D*(Q:ℝ)^b) :
      (∑ M, ENNReal.ofReal (v M))/(Q:ℝ≥0∞)^((s+1)*(t+1)) ≤ ENNReal.ofReal D*(Q:ℝ≥0∞)^b := by
    have hh := ENNReal.ofReal_le_ofReal H
    rwa [ENNReal.ofReal_div_of_pos (pow_pos hQ _), ENNReal.ofReal_sum_of_nonneg (fun M _ => hv M),
      ENNReal.ofReal_pow hQ.le, ENNReal.ofReal_mul hD.le, ← ENNReal.ofReal_rpow_of_pos hQ,
      ENNReal.ofReal_natCast] at hh
  by_cases he : e ∈ cutCoordinates C
  · let u := (cutMatrixEdgeEquiv C).symm ⟨e,he⟩
    have hu : cutMatrixEdge C u.1 u.2 = ⟨e,he⟩ := (cutMatrixEdgeEquiv C).apply_symm_apply _
    let w (x : ZMod Q) (n : ℕ) : ℝ≥0∞ := if IsUnit x then (n:ℝ≥0∞)^(-τ) else 0
    have htr := cutMoment_transport C eS eT u.1 u.2 w
    simp only [if_pos he]
    refine le_trans (le_of_eq ?_) (hcast _ (hg (eS u.1) (eT u.2)) _ ((h p m).2 (eS u.1) (eT u.2)))
    rw [ZMod.card] at htr
    convert htr using 1
    · apply lintegral_congr
      intro z
      simp [pinnedCutFactor, he, w, hu, arithmeticCutFactor]
    · congr 1
      apply Finset.sum_congr rfl
      intro M _
      simp only [g, w]
      split <;> simp [ofReal_matrixWeight]
  · let i := eS.symm 0
    let j := eT.symm 0
    let w (_ : ZMod Q) (n : ℕ) : ℝ≥0∞ := (n:ℝ≥0∞)^(-τ)
    have htr := cutMoment_transport C eS eT i j w
    simp only [if_neg he]
    refine le_trans (le_of_eq ?_) (hcast _ (fun M => matrixWeight_nonneg τ (2 • M)) _ (h p m).1)
    rw [ZMod.card] at htr
    convert htr using 1
    · apply lintegral_congr
      intro z
      simp [pinnedCutFactor, he, w, arithmeticCutFactor]
    · congr 1
      apply Finset.sum_congr rfl
      intro M _
      exact ofReal_matrixWeight τ (2 • M)

end
end LottTheorems.Simplex
