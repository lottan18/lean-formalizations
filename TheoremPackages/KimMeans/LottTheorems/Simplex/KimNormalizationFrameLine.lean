import LottTheorems.Simplex.KimBlocks
import LottTheorems.Simplex.KimNormalizationFrameGrid

/-! # Primitive lines and their generators

Every nonzero vector in the frame belongs to a unique primitive
line. Its length is the height of that line times the absolute
value of its nonzero integer coordinate. -/

noncomputable section
open MeasureTheory Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped Pointwise
namespace LottTheorems.Simplex.Kim
variable {n : ℕ}

def lineBasis (L : QuotientLattices n 1) : Basis (Fin 1) ℤ L.val :=
  finBasisOfFinrankEq ℤ L.val L.property.2

def lineGenerator (L : QuotientLattices n 1) : Fin n → ℤ := (lineBasis L 0).val

theorem lineGenerator_ne (L : QuotientLattices n 1) : lineGenerator L ≠ 0 :=
  fun h => (lineBasis L).ne_zero 0 (Subtype.ext h)

theorem lineGenerator_mem (L : QuotientLattices n 1) : lineGenerator L ∈ L.val :=
  (lineBasis L 0).property

theorem lineGenerator_repr (L : QuotientLattices n 1) {z : Fin n → ℤ} (hz : z ∈ L.val) :
    ∃ m : ℤ, m • lineGenerator L = z := by
  let v : L.val := ⟨z,hz⟩
  have h := (lineBasis L).sum_repr v
  rw [Fin.sum_univ_one] at h
  exact ⟨(lineBasis L).repr v 0,congrArg Subtype.val h⟩

theorem lineGenerator_norm (x : RealSL n) (L : QuotientLattices n 1) :
    ‖vectorAt x (lineGenerator L)‖ = kimHeight L.val x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (kimHeight_pos _ _).le).mp
  rw [kimHeight,transportedDet_sq_gram _ _ (lineBasis L),Matrix.det_fin_one,Matrix.gram_apply,
    real_inner_self_eq_norm_sq]
  rfl

theorem line_multiple_norm (x : RealSL n) (L : QuotientLattices n 1) (m : ℤ) :
    ‖vectorAt x (m • lineGenerator L)‖ = |(m:ℝ)| * kimHeight L.val x := by
  rw [map_smul,← Int.cast_smul_eq_zsmul ℝ,norm_smul,Real.norm_eq_abs,lineGenerator_norm]

theorem exists_line {z : Fin n → ℤ} (hz : z ≠ 0) :
    ∃ L : QuotientLattices n 1, z ∈ L.val := by
  let W := Submodule.span ℝ {integerEmbedding n z}
  have hm : z ∈ integerPoints W := Submodule.mem_span_singleton_self _
  have hs : realSpan (integerPoints W) = W := by
    refine le_antisymm (realSpan_integerPoints_le W) ?_
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨z,hm,rfl⟩)
  refine ⟨⟨integerPoints W,integerPoints_primitive _,?_⟩,hm⟩
  rw [← realSpan_rank_eq,hs]
  exact finrank_span_singleton ((map_ne_zero_iff (integerEmbedding n)
    (integerEmbedding_injective n)).mpr hz)

theorem line_unique {z : Fin n → ℤ} (hz : z ≠ 0) {L K : QuotientLattices n 1}
    (hL : z ∈ L.val) (hK : z ∈ K.val) : L = K := by
  have h (A : QuotientLattices n 1) (ha : z ∈ A.val) :
      Submodule.span ℝ {integerEmbedding n z} = realSpan A.val := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨z,ha,rfl⟩
    rw [realSpan_rank_eq,A.property.2]
    exact finrank_span_singleton ((map_ne_zero_iff (integerEmbedding n)
      (integerEmbedding_injective n)).mpr hz)
  exact Subtype.ext (L.property.1.trans
    ((congrArg integerPoints ((h L hL).symm.trans (h K hK))).trans K.property.1.symm))

theorem exists_short_line (x : RealSL n) {v : Ambient n} (hv : v ∈ frameGrid x)
    (hne : v ≠ 0) : ∃ L : QuotientLattices n 1, kimHeight L.val x ≤ ‖v‖ := by
  obtain ⟨z,hz⟩ := (mem_frameGrid x v).mp hv
  change vectorAt x z = v at hz
  subst v
  have hz' : z ≠ 0 := fun h => hne (h ▸ map_zero _)
  obtain ⟨L,hL⟩ := exists_line hz'
  obtain ⟨m,hm⟩ := lineGenerator_repr L hL
  have hmn : m ≠ 0 := fun h => hz' (by rw [← hm,h,zero_smul])
  refine ⟨L,?_⟩
  rw [← hm,line_multiple_norm]
  exact le_mul_of_one_le_left (kimHeight_pos _ _).le (by exact_mod_cast Int.one_le_abs hmn)

end LottTheorems.Simplex.Kim
