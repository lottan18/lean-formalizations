import LottTheorems.Simplex.DirectPacking

/-! Counting cyclic extensions of a fixed integral lattice. -/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeGeometry MeasureTheory Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000

abbrev DirectLattice (n : ℕ) := Submodule ℤ (Fin n → ℤ)

def directPerp {n : ℕ} (L : DirectLattice n) (x : Fin n → ℤ) :=
  (realSpan L)ᗮ.orthogonalProjectionOnto (integerEmbedding n x)

theorem direct_coset_count {n j : ℕ} (L : DirectLattice n)
    (hr : finrank ℤ L = j) {I : Type*} [Fintype I] (x : I → Fin n → ℤ)
    (h : ∀ i k, x i - x k ∈ L → i = k)
    {T : ℝ} (ht : 1 ≤ T) (hx : ∀ i, ‖directPerp L (x i)‖ ≤ T) :
    (Fintype.card I:ℝ) ≤ directCost n j * latticeDet L * T^(n-j) := by
  let W := realSpan L
  let K := latticeInSpan L
  let u i := W.orthogonalProjectionOnto (integerEmbedding n (x i))
  let v i := directPerp L (x i)
  let z (p : K) := (latticeEquivInSpan L).symm p
  have hz (p : K) : integerEmbedding n (z p).val = (p.val : Ambient n) :=
    congrArg (fun a : K => (a.val : Ambient n)) ((latticeEquivInSpan L).apply_symm_apply p)
  have he (p : K) (i : I) :
      integerEmbedding n ((z p).val + x i) = ((p.val + u i : W) : Ambient n) + (v i : Ambient n) := by
    rw [map_add,hz]
    change _ = (p.val : Ambient n) + W.starProjection (integerEmbedding n (x i)) +
      Wᗮ.starProjection (integerEmbedding n (x i))
    rw [add_assoc,Submodule.starProjection_add_starProjection_orthogonal]
  have hsep (i k : I) (p q : K) (heq : ‖(p.val+u i)-(q.val+u k)‖ + ‖v i-v k‖ < 1) :
      i=k ∧ p=q := by
    have hh : ‖integerEmbedding n (((z p).val + x i) - ((z q).val + x k))‖ < 1 := by
      rw [map_sub,he,he,add_sub_add_comm]
      exact lt_of_le_of_lt (norm_add_le _ _) heq
    have hh' := sub_eq_zero.mp (integer_norm_lt_one _ hh)
    have hi := h i k (by
      rw [show x i - x k = (z q).val - (z p).val by
        apply sub_eq_sub_iff_add_eq_add.mpr
        simpa only [add_comm] using hh']
      exact L.sub_mem (z q).property (z p).property)
    subst k
    exact ⟨rfl,(latticeEquivInSpan L).symm.injective (Subtype.ext (add_right_cancel hh'))⟩
  have hw : finrank ℝ W = j := (realSpan_rank_eq _).trans hr
  have hw' : finrank ℝ Wᗮ = n-j := by
    have hh := W.finrank_add_finrank_orthogonal
    rw [hw,show finrank ℝ (Ambient n) = n by simp [Ambient]] at hh
    omega
  have hpack := directTubePacking K u v ht hx hsep
  rw [hw,hw',mul_pow] at hpack
  have hp := directBall_pos j
  have hp' := directBall_pos (n-j)
  unfold directCost latticeDet
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity)).mpr (hpack.trans_eq (by dsimp only [K]; ring))

/-- One step of a complete integral flag. -/
def DirectStep {n : ℕ} (L U : DirectLattice n) : Prop :=
  ∃ x : Fin n → ℤ, U = L ⊔ Submodule.span ℤ {x} ∧ integerEmbedding n x ∉ realSpan L

theorem directStep_unique {n : ℕ} (L : DirectLattice n) {x y : Fin n → ℤ}
    (h : x-y ∈ L) : L ⊔ Submodule.span ℤ {x} = L ⊔ Submodule.span ℤ {y} := by
  have hh (x y : Fin n → ℤ) (he : x-y ∈ L) : L ⊔ Submodule.span ℤ {x} ≤ L ⊔ Submodule.span ℤ {y} := by
    refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟩
    exact Submodule.mem_sup.mpr ⟨x-y,he,y,Submodule.mem_span_singleton_self _,sub_add_cancel x y⟩
  exact le_antisymm (hh _ _ h) (hh _ _ (by simpa only [neg_sub] using L.neg_mem h))

end
end LottTheorems.Simplex
