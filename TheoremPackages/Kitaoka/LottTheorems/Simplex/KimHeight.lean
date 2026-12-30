import LottTheorems.Simplex.KimRadial
import LottTheorems.Simplex.FlagVolume

/-! Determinant heights in the unfolding of Kim's two-step average.
We use column vectors, so a left translate of the lattice parameter
acts on the integral basis by the inverse integer matrix. -/
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
noncomputable section
namespace LottTheorems.Simplex
variable {n : ℕ}

theorem transportedDet_sq_gram {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Ambient n →L[ℝ] Ambient n) (L : Submodule ℤ (Fin n → ℤ)) (b : Basis ι ℤ L) :
    transportedDet g L ^ 2 =
      (Matrix.gram ℝ (fun i => g (integerEmbedding n (b i).val))).det := by
  let e : Fin (finrank ℝ (realSpan L)) ≃ ι := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, realSpan_rank_eq, Module.finrank_eq_card_basis b])
  let B := (stdOrthonormalBasis ℝ (realSpan L)).reindex e
  let z := b.map (latticeEquivInSpan L)
  let T := B.toBasis.constr ℝ (fun i => (z i : realSpan L))
  have hz (i) : T (B i) = (z i : realSpan L) := B.toBasis.constr_basis ℝ _ i
  have hT : T.normDet ^ 2 = latticeDet L ^ 2 := by
    rw [latticeDet_sq_eq_gram L z B]
    have h := T.normDet_sq_eq_det_gram B
    simp only [hz] at h
    exact h
  let A := g.toLinearMap.domRestrict (realSpan L)
  have h := (A.comp T).normDet_sq_eq_det_gram B
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ rfl, mul_pow, hT] at h
  simp only [LinearMap.comp_apply, hz] at h
  rw [transportedDet, mul_pow]
  exact h

def kimHeight (L : Submodule ℤ (Fin n → ℤ)) (x : RealSL n) : ℝ :=
  transportedDet (inverseFrame x).toContinuousLinearMap L

theorem continuous_kimHeight (L : Submodule ℤ (Fin n → ℤ)) :
    Continuous (kimHeight L) := by
  let b := Module.finBasis ℤ L
  let w := fun i => integerEmbedding n (b i).val
  convert (continuous_mapped_gramVolume w).comp
    (frame_continuous.comp (continuous_inv : Continuous (fun x : RealSL n => x⁻¹))) using 1
  funext x
  change transportedDet (inverseFrame x).toContinuousLinearMap L =
    Real.sqrt (Matrix.gram ℝ (fun i => (inverseFrame x).toContinuousLinearMap (integerEmbedding n (b i).val))).det
  rw [← transportedDet_sq_gram (inverseFrame x).toContinuousLinearMap L b,
    Real.sqrt_sq (transportedDet_nonneg _ _)]

theorem kimHeight_map (x : RealSL n) (u : IntegerSL n) (L : Submodule ℤ (Fin n → ℤ)) :
    kimHeight (L.map (Matrix.SpecialLinearGroup.toLin' u).toLinearMap) x =
    kimHeight L ((integerCast n u)⁻¹ * x) := by
  let b := Module.finBasis ℤ L
  let e := Matrix.SpecialLinearGroup.toLin' u
  apply (sq_eq_sq₀ (transportedDet_nonneg _ _) (transportedDet_nonneg _ _)).mp
  rw [transportedDet_sq_gram _ _ (b.map (e.submoduleMap L)), transportedDet_sq_gram _ _ b]
  congr 2
  funext i
  change frame x⁻¹ (integerEmbedding n (Matrix.SpecialLinearGroup.toLin' u (b i).val)) =
    frame ((integerCast n u)⁻¹ * x)⁻¹ (integerEmbedding n (b i).val)
  rw [mul_inv_rev, inv_inv, frame_mul, ContinuousLinearEquiv.trans_apply,
    frame_integerCast_apply]

end LottTheorems.Simplex
end
