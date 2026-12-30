import LottTheorems.Simplex.DirectStep

/-! The ratio of consecutive lattice determinants is a projected length. -/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeGeometry Module Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000

theorem direct_gram_append {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] (b : ι → E) (x : E)
    (W : Submodule ℝ E) (hW : Submodule.span ℝ (Set.range b) = W) :
    (gram ℝ (Sum.elim b (fun _ : Unit => x))).det =
      (gram ℝ b).det * ‖Wᗮ.orthogonalProjectionOnto x‖^2 := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ (v:=b)).mp
    (by rw [hW]; exact W.starProjection_apply_mem x)
  let A := gram ℝ b
  let B : Matrix ι Unit ℝ := fun i _ => inner ℝ (b i) x
  let C : Matrix Unit ι ℝ := fun _ i => inner ℝ x (b i)
  let D : Matrix Unit Unit ℝ := fun _ _ => inner ℝ x x
  let L : Matrix ι Unit ℝ := fun i _ => c i
  have hinner (z : E) (hz : z ∈ W) : inner ℝ z (W.starProjection x) = inner ℝ z x := by
    have h := (Submodule.mem_orthogonal W _).mp (Submodule.sub_starProjection_mem_orthogonal x) z hz
    rw [inner_sub_right] at h
    exact (sub_eq_zero.mp h).symm
  have hB : A * L = B := by
    ext i j
    change ∑ k, inner ℝ (b i) (b k) * c k = inner ℝ (b i) x
    rw [← hinner (b i) (by rw [← hW]; exact Submodule.subset_span (Set.mem_range_self i)),
      ← hc,inner_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right,mul_comm]
  have hD : (- (C * L) + D).det = ‖Wᗮ.orthogonalProjectionOnto x‖^2 := by
    rw [det_unique]
    change -(∑ k, inner ℝ x (b k) * c k) + inner ℝ x x = _
    have he : ∑ k, inner ℝ x (b k) * c k = inner ℝ x (W.starProjection x) := by
      rw [← hc,inner_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right,mul_comm]
    rw [he,Submodule.orthogonalProjectionOnto_orthogonal]
    change _ = ‖x - W.starProjection x‖^2
    rw [← real_inner_self_eq_norm_sq, inner_sub_left,inner_sub_right,inner_sub_right,
      hinner _ (W.starProjection_apply_mem x)]
    ring
  let M := fromBlocks (1 : Matrix ι ι ℝ) (-L) 0 (1 : Matrix Unit Unit ℝ)
  have hm : M.det = 1 := by simp [M]
  have he : gram ℝ (Sum.elim b (fun _ : Unit => x)) = fromBlocks A B C D := by
    ext (i|i) (j|j) <;> rfl
  rw [he,← mul_one (fromBlocks A B C D).det,← hm,← det_mul]
  unfold M
  simp only [fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,Matrix.mul_neg,add_zero,hB,
    neg_add_cancel,det_fromBlocks_zero₁₂,hD]
  rfl

def directAdjoin {n : ℕ} (L : DirectLattice n) (x : Fin n → ℤ) :=
  L ⊔ Submodule.span ℤ {x}

theorem directAdjoin_det {n : ℕ} (L : DirectLattice n) (x : Fin n → ℤ)
    (hx : integerEmbedding n x ∉ realSpan L) :
    latticeDet (directAdjoin L x) = latticeDet L * ‖directPerp L x‖ := by
  let b := Module.finBasis ℤ L
  let v := fun i => (b i).val
  let w := Sum.elim v (fun _ : Unit => x)
  have hv : Submodule.span ℤ (Set.range v) = L := span_basis_subtype L b
  have hw : Submodule.span ℤ (Set.range w) = directAdjoin L x := by
    simp only [w,Set.Sum.elim_range,Submodule.span_union,hv,Set.range_const,directAdjoin]
  have hd : (gram ℝ (integerEmbedding n ∘ w)).det = latticeDet L ^ 2 * ‖directPerp L x‖^2 := by
    rw [show integerEmbedding n ∘ w =
      Sum.elim (integerEmbedding n ∘ v) (fun _ : Unit => integerEmbedding n x) by
        funext i; cases i <;> rfl,
      direct_gram_append _ _ (realSpan L) (by rw [← realSpan_integerSpan,hv]),
      latticeDet_sq_eq_basis_gram L b]
    rfl
  have hp : directPerp L x ≠ 0 := by
    unfold directPerp
    rw [Ne,Submodule.orthogonalProjectionOnto_eq_zero_iff,Submodule.orthogonal_orthogonal]
    exact hx
  have hi : LinearIndependent ℝ (integerEmbedding n ∘ w) :=
    linearIndependent_of_det_gram_ne_zero (𝕜:=ℝ)
      (by rw [hd]; have := latticeDet_pos L; positivity)
  have hi' : LinearIndependent ℤ w :=
    LinearIndependent.of_comp (integerEmbedding n) (hi.restrict_scalars' ℤ)
  apply (sq_eq_sq₀ (latticeDet_nonneg _) (mul_nonneg (latticeDet_nonneg _) (norm_nonneg _))).mp
  rw [← hw,latticeDet_sq_span_independent w hi',mul_pow,hd]

theorem direct_step_count {n j : ℕ} (L : DirectLattice n)
    (hr : finrank ℤ L = j) {I : Type*} [Fintype I] (U : I → DirectLattice n)
    (hi : Function.Injective U) (hs : ∀ i, DirectStep L (U i))
    {D : ℝ} (hd : latticeDet L ≤ D) (hu : ∀ i, latticeDet (U i) ≤ D) :
    (Fintype.card I:ℝ) ≤ directCost n j * latticeDet L * (D/latticeDet L)^(n-j) := by
  choose x he hx using hs
  refine direct_coset_count L hr x ?_ ((one_le_div (latticeDet_pos L)).mpr hd) ?_
  · intro i k h
    apply hi
    rw [he,he,directStep_unique L h]
  · intro i
    have h := hu i
    rw [he] at h
    change latticeDet (directAdjoin L (x i)) ≤ D at h
    rw [directAdjoin_det _ _ (hx i)] at h
    exact (le_div_iff₀ (latticeDet_pos L)).mpr (by rwa [mul_comm])

end
end LottTheorems.Simplex
