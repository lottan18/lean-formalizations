import LottTheorems.Simplex.KimUnfold

/-! The quotient determinant in Kim, §5. Project all of the second
block at once. Multiplication by a block unipotent matrix removes
the components parallel to the first block without changing volume. -/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open SimplexDensity.UnimodularSpace Module Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000

theorem kim_block_gram {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : ι → E) (v : κ → E)
    (W : Submodule ℝ E) (hW : Submodule.span ℝ (Set.range b) = W) :
    (gram ℝ (Sum.elim b v)).det = (gram ℝ b).det *
      (gram ℝ (fun j => Wᗮ.orthogonalProjectionOnto (v j))).det := by
  have hs (j : κ) : W.starProjection (v j) ∈ Submodule.span ℝ (Set.range b) := by
    rw [hW]; exact W.starProjection_apply_mem _
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ (v:=b)).mp (hs j)
  let A := gram ℝ b
  let B : Matrix ι κ ℝ := fun i j => inner ℝ (b i) (v j)
  let C : Matrix κ ι ℝ := fun i j => inner ℝ (v i) (b j)
  let D := gram ℝ v
  let L : Matrix ι κ ℝ := fun i j => c j i
  have hinner (z : E) (hz : z ∈ W) (j : κ) :
      inner ℝ z (W.starProjection (v j)) = inner ℝ z (v j) := by
    have h := (Submodule.mem_orthogonal W _).mp
      (Submodule.sub_starProjection_mem_orthogonal (v j)) z hz
    rw [inner_sub_right] at h
    exact (sub_eq_zero.mp h).symm
  have hB : A * L = B := by
    ext i j
    change ∑ k, inner ℝ (b i) (b k) * c j k = inner ℝ (b i) (v j)
    rw [← hinner (b i) (by rw [← hW]; exact Submodule.subset_span (Set.mem_range_self i)),
      ← hc,inner_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right,mul_comm]
  have hD : - (C * L) + D = gram ℝ (fun j => Wᗮ.orthogonalProjectionOnto (v j)) := by
    ext i j
    change -(∑ k, inner ℝ (v i) (b k) * c j k) + inner ℝ (v i) (v j) =
      inner ℝ (Wᗮ.orthogonalProjectionOnto (v i)) (Wᗮ.orthogonalProjectionOnto (v j))
    have he : ∑ k, inner ℝ (v i) (b k) * c j k = inner ℝ (v i) (W.starProjection (v j)) := by
      rw [← hc,inner_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right,mul_comm]
    simp only [he,Submodule.orthogonalProjectionOnto_orthogonal]
    change _ = inner ℝ (v i - W.starProjection (v i)) (v j - W.starProjection (v j))
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hinner _ (W.starProjection_apply_mem _)]
    ring
  let M := fromBlocks (1 : Matrix ι ι ℝ) (-L) 0 (1 : Matrix κ κ ℝ)
  have hm : M.det = 1 := by simp [M]
  have he : gram ℝ (Sum.elim b v) = fromBlocks A B C D := by
    ext (i|i) (j|j) <;> rfl
  rw [he,← mul_one (fromBlocks A B C D).det,← hm,← det_mul]
  unfold M
  simp only [fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,Matrix.mul_neg,add_zero,hB,
    neg_add_cancel,det_fromBlocks_zero₁₂,hD]
  rfl

theorem kimHeight_pos {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) (x : RealSL n) :
    0 < kimHeight L x := by
  let g := (inverseFrame x).toLinearMap.domRestrict (realSpan L)
  have hi : Function.Injective g := fun _ _ h => Subtype.ext ((inverseFrame x).injective h)
  have hp : g.normDet ≠ 0 := fun h =>
    (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hi)
  exact mul_pos (lt_of_le_of_ne g.normDet_nonneg (Ne.symm hp)) (latticeDet_pos L)

/-- The height of the quotient in the induced Euclidean metric. The
orthogonal projection kills the ambiguity in the integral lifts. -/
theorem kim_quotient_height {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (x : RealSL n)
    (A B : Submodule ℤ (Fin n → ℤ)) (hA : IsPrimitive A) (hAB : A ≤ B)
    (a : Basis ι ℤ A) (c : Basis κ ℤ (B ⧸ A.comap B.subtype)) :
    let b := primitiveInnerBasis A B hA hAB a c
    let v := fun i => inverseFrame x (integerEmbedding n (a i).val)
    let W := Submodule.span ℝ (Set.range v)
    let q := fun j => Wᗮ.orthogonalProjectionOnto
      (inverseFrame x (integerEmbedding n (b (.inr j)).val))
    kimHeight B x / kimHeight A x = Real.sqrt (gram ℝ q).det := by
  intro b v W q
  let f := (inverseFrame x).toContinuousLinearMap
  let w := fun j : κ => f (integerEmbedding n (b (.inr j)).val)
  have hb : (fun i => f (integerEmbedding n (b i).val)) = Sum.elim v w := by
    funext i
    cases i with
    | inl i => simp only [b,primitiveInnerBasis_inl];rfl
    | inr j => rfl
  have hd : kimHeight B x ^ 2 = kimHeight A x ^ 2 * (gram ℝ q).det := by
    change transportedDet f B ^ 2 = transportedDet f A ^ 2 * _
    rw [transportedDet_sq_gram f B b, hb, kim_block_gram v w W rfl,
      transportedDet_sq_gram f A a]
    rfl
  have ha := kimHeight_pos A x
  have hc := kimHeight_pos B x
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [div_pow,hd,Real.sq_sqrt (posSemidef_gram ℝ q).det_nonneg]
  field_simp

end
end LottTheorems.Simplex
