import SimplexDensity.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Tactic

/-!
# Saturated row lattices and the flags attached to orthogonal integer matrices

The ambient real vector space uses the Euclidean norm. Integer lattices are
submodules of `Fin n → ℤ`, and saturation is the inverse image of a real row
space under the standard coordinate embedding. This file proves the algebraic
flag construction; no determinant or lattice-point counting estimate is assumed.
-/

noncomputable section
open scoped BigOperators
open Module MeasureTheory

namespace SimplexDensity.LatticeGeometry

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The coordinate embedding of integer vectors in Euclidean space. -/
def integerEmbedding (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] Ambient n where
  toFun x := WithLp.toLp 2 (fun j => (x j : ℝ))
  map_add' x y := by ext j; simp
  map_smul' k x := by ext j; simp

@[simp] theorem integerEmbedding_apply (n : ℕ) (x : Fin n → ℤ) (j : Fin n) :
    integerEmbedding n x j = (x j : ℝ) := rfl

theorem integerEmbedding_injective (n : ℕ) : Function.Injective (integerEmbedding n) := by
  intro x y h
  funext j
  have hcoord := congrArg (fun v : Ambient n => v j) h
  change (x j : ℝ) = (y j : ℝ) at hcoord
  exact_mod_cast hcoord

def rowVector {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) (i : Fin s) : Ambient n :=
  integerEmbedding n (M i)

def rowSpace {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) : Submodule ℝ (Ambient n) :=
  Submodule.span ℝ (Set.range (rowVector M))

def rowRank {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) : ℕ :=
  finrank ℝ (rowSpace M)

theorem rowVector_mem_rowSpace {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) (i : Fin s) :
    rowVector M i ∈ rowSpace M := Submodule.subset_span ⟨i, rfl⟩

theorem rowRank_le {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) : rowRank M ≤ s := by
  change (Set.range (rowVector M)).finrank ℝ ≤ s
  exact (finrank_range_le_card (R := ℝ) (rowVector M)).trans_eq (Fintype.card_fin s)

/-- Integer points of a real subspace. -/
def integerPoints {n : ℕ} (W : Submodule ℝ (Ambient n)) : Submodule ℤ (Fin n → ℤ) :=
  (W.restrictScalars ℤ).comap (integerEmbedding n)

@[simp] theorem mem_integerPoints {n : ℕ} (W : Submodule ℝ (Ambient n)) (x : Fin n → ℤ) :
    x ∈ integerPoints W ↔ integerEmbedding n x ∈ W := Iff.rfl

theorem integerPoints_mono {n : ℕ} {U V : Submodule ℝ (Ambient n)} (h : U ≤ V) :
    integerPoints U ≤ integerPoints V := fun _ hx => h hx

/-- Saturation of the row lattice inside `ℤⁿ`. -/
def saturatedRowLattice {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    Submodule ℤ (Fin n → ℤ) := integerPoints (rowSpace M)

def realSpan {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) : Submodule ℝ (Ambient n) :=
  Submodule.span ℝ (integerEmbedding n '' (L : Set (Fin n → ℤ)))

/-- Primitive means equal to the integer points of the real span. -/
def IsPrimitive {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) : Prop :=
  L = integerPoints (realSpan L)

theorem row_mem_saturatedRowLattice {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ)
    (i : Fin s) : M i ∈ saturatedRowLattice M := rowVector_mem_rowSpace M i

theorem realSpan_integerPoints_le {n : ℕ} (W : Submodule ℝ (Ambient n)) :
    realSpan (integerPoints W) ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact hx

theorem realSpan_saturatedRowLattice {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    realSpan (saturatedRowLattice M) = rowSpace M := by
  apply le_antisymm (realSpan_integerPoints_le _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨M i, row_mem_saturatedRowLattice M i, rfl⟩

theorem saturatedRowLattice_primitive {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    IsPrimitive (saturatedRowLattice M) := by
  unfold IsPrimitive
  rw [realSpan_saturatedRowLattice]
  rfl

theorem integerPoints_primitive {n : ℕ} (W : Submodule ℝ (Ambient n)) :
    IsPrimitive (integerPoints W) := by
  apply le_antisymm
  · intro x hx
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  · exact integerPoints_mono (realSpan_integerPoints_le W)

/-- The usual divisibility characterization also follows directly. -/
theorem integerPoints_saturated {n : ℕ} (W : Submodule ℝ (Ambient n))
    {k : ℤ} (hk : k ≠ 0) {x : Fin n → ℤ} (hx : k • x ∈ integerPoints W) :
    x ∈ integerPoints W := by
  have hcast : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hmul : (k : ℝ) • integerEmbedding n x ∈ W := by
    simpa only [mem_integerPoints, map_smul, Int.cast_smul_eq_zsmul] using hx
  have h := W.smul_mem (k : ℝ)⁻¹ hmul
  change integerEmbedding n x ∈ W
  simpa only [smul_smul, inv_mul_cancel₀ hcast, one_smul] using h

theorem row_inner_eq {s t n : ℕ} (U : Matrix (Fin s) (Fin n) ℤ)
    (V : Matrix (Fin t) (Fin n) ℤ) (i : Fin s) (j : Fin t) :
    inner ℝ (rowVector U i) (rowVector V j) = ((U * V.transpose) i j : ℝ) := by
  simp [rowVector, integerEmbedding, EuclideanSpace.inner_toLp_toLp,
    Matrix.mul_apply, dotProduct, mul_comm]

theorem rowSpace_le_orthogonal {s t n : ℕ} {U : Matrix (Fin s) (Fin n) ℤ}
    {V : Matrix (Fin t) (Fin n) ℤ} (h : U * V.transpose = 0) :
    rowSpace V ≤ (rowSpace U)ᗮ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change rowVector V j ∈ (rowSpace U)ᗮ
  rw [Submodule.mem_orthogonal]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [row_inner_eq, h]
      simp
  | zero => simp
  | add x y hx hy hx' hy' => simp only [inner_add_left, hx', hy', add_zero]
  | smul a x hx hx' => simp only [inner_smul_left, hx', mul_zero]

theorem rowRank_add_le {s t n : ℕ} {U : Matrix (Fin s) (Fin n) ℤ}
    {V : Matrix (Fin t) (Fin n) ℤ} (h : U * V.transpose = 0) :
    rowRank U + rowRank V ≤ n := by
  have hle := Submodule.finrank_mono (rowSpace_le_orthogonal h)
  have hdim := (rowSpace U).finrank_add_finrank_orthogonal
  simp only [finrank_euclideanSpace_fin] at hdim
  dsimp [rowRank]
  omega

theorem saturatedRowLattice_le_orthogonal {s t n : ℕ} {U : Matrix (Fin s) (Fin n) ℤ}
    {V : Matrix (Fin t) (Fin n) ℤ} (h : U * V.transpose = 0) :
    saturatedRowLattice V ≤ integerPoints ((rowSpace U)ᗮ) :=
  integerPoints_mono (rowSpace_le_orthogonal h)

theorem rowSpace_eq_bot_iff {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    rowSpace M = ⊥ ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    have hz := rowVector_mem_rowSpace M i
    rw [h] at hz
    have heq : rowVector M i = 0 := hz
    have hcoord := congrArg (fun v : Ambient n => v j) heq
    change (M i j : ℝ) = 0 at hcoord
    exact_mod_cast hcoord
  · rintro rfl
    simp [rowSpace, rowVector]
    intro i
    exact map_zero (integerEmbedding n)

theorem rowRank_eq_zero_iff {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    rowRank M = 0 ↔ M = 0 := by
  change finrank ℝ (rowSpace M) = 0 ↔ _
  rw [Submodule.finrank_eq_zero, rowSpace_eq_bot_iff]

theorem rowRank_pos_iff {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    0 < rowRank M ↔ M ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, rowRank_eq_zero_iff]

/-- A real flag stores the two spaces whose integer points are the primitive
flag in the appendix. -/
structure RealFlag (n : ℕ) where
  lower : Submodule ℝ (Ambient n)
  upper : Submodule ℝ (Ambient n)
  inclusion : lower ≤ upper

@[ext] theorem RealFlag.ext {n : ℕ} {F G : RealFlag n}
    (hlower : F.lower = G.lower) (hupper : F.upper = G.upper) : F = G := by
  cases F
  cases G
  cases hlower
  cases hupper
  rfl

def matrixFlag {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n) : RealFlag n where
  lower := rowSpace (Trace.integerMatrix p.val.1)
  upper := (rowSpace (Trace.integerMatrix p.val.2))ᗮ
  inclusion := by
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    exact (rowSpace (Trace.integerMatrix p.val.1)).inner_left_of_mem_orthogonal
      hx (rowSpace_le_orthogonal p.property hy)

theorem matrixFlag_primitive {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n) :
    IsPrimitive (integerPoints (matrixFlag p).lower) ∧
      IsPrimitive (integerPoints (matrixFlag p).upper) :=
  ⟨integerPoints_primitive _, integerPoints_primitive _⟩

theorem matrixFlag_integer_inclusion {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n) :
    integerPoints (matrixFlag p).lower ≤ integerPoints (matrixFlag p).upper :=
  integerPoints_mono (matrixFlag p).inclusion

theorem matrixFlag_recovers_row_lattices {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n) :
    integerPoints (matrixFlag p).lower = saturatedRowLattice (Trace.integerMatrix p.val.1) ∧
      integerPoints ((matrixFlag p).upperᗮ) = saturatedRowLattice (Trace.integerMatrix p.val.2) := by
  constructor
  · rfl
  · simp only [matrixFlag, Submodule.orthogonal_orthogonal, saturatedRowLattice]

theorem matrixFlag_upper_rank {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n) :
    finrank ℝ (matrixFlag p).upper = n - rowRank (Trace.integerMatrix p.val.2) := by
  have h := (rowSpace (Trace.integerMatrix p.val.2)).finrank_add_finrank_orthogonal
  simp only [finrank_euclideanSpace_fin] at h
  change finrank ℝ (rowSpace (Trace.integerMatrix p.val.2))ᗮ = _
  dsimp [rowRank]
  omega

theorem matrixFlag_rank_bounds {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n)
    (hn : s + t < n)
    (hU : Trace.integerMatrix p.val.1 ≠ 0) (hV : Trace.integerMatrix p.val.2 ≠ 0) :
    0 < finrank ℝ (matrixFlag p).lower ∧
      finrank ℝ (matrixFlag p).lower ≤ s ∧
      n - t ≤ finrank ℝ (matrixFlag p).upper ∧
      finrank ℝ (matrixFlag p).upper < n ∧
      finrank ℝ (matrixFlag p).lower < finrank ℝ (matrixFlag p).upper := by
  have hr := rowRank_le (Trace.integerMatrix p.val.1)
  have hu := rowRank_le (Trace.integerMatrix p.val.2)
  have hrpos := (rowRank_pos_iff _).mpr hU
  have hupos := (rowRank_pos_iff _).mpr hV
  have hlower : finrank ℝ (matrixFlag p).lower = rowRank (Trace.integerMatrix p.val.1) := rfl
  rw [hlower, matrixFlag_upper_rank]
  omega

theorem matrixFlag_eq_iff_lattices_eq {R s t n : ℕ} (p q : Trace.OrthogonalPairs R s t n) :
    matrixFlag p = matrixFlag q ↔
      saturatedRowLattice (Trace.integerMatrix p.val.1) =
        saturatedRowLattice (Trace.integerMatrix q.val.1) ∧
      saturatedRowLattice (Trace.integerMatrix p.val.2) =
        saturatedRowLattice (Trace.integerMatrix q.val.2) := by
  constructor
  · intro h
    have hl := congrArg (fun F : RealFlag n => integerPoints F.lower) h
    have hu := congrArg (fun F : RealFlag n => integerPoints (F.upperᗮ)) h
    refine ⟨hl, ?_⟩
    change integerPoints (rowSpace (Trace.integerMatrix p.val.2)) =
      integerPoints (rowSpace (Trace.integerMatrix q.val.2))
    simpa only [matrixFlag, Submodule.orthogonal_orthogonal] using hu
  · rintro ⟨hU, hV⟩
    apply RealFlag.ext
    · change rowSpace (Trace.integerMatrix p.val.1) = rowSpace (Trace.integerMatrix q.val.1)
      simpa only [realSpan_saturatedRowLattice] using congrArg realSpan hU
    · have h := congrArg realSpan hV
      simp only [realSpan_saturatedRowLattice] at h
      exact congrArg Submodule.orthogonal h

/-- The finite set of flags actually produced by bounded orthogonal pairs. -/
abbrev OccurringFlags (R s t n : ℕ) := Set.range (@matrixFlag R s t n)

instance occurringFlagsFintype (R s t n : ℕ) : Fintype (OccurringFlags R s t n) :=
  Fintype.ofFinite _

def flagEncoding {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n) : OccurringFlags R s t n :=
  ⟨matrixFlag p, ⟨p, rfl⟩⟩

theorem flagEncoding_surjective (R s t n : ℕ) : Function.Surjective (@flagEncoding R s t n) := by
  rintro ⟨F, p, rfl⟩
  exact ⟨p, rfl⟩

theorem occurringFlags_card_le (R s t n : ℕ) :
    Fintype.card (OccurringFlags R s t n) ≤ Trace.orthogonalPairCount R s t n :=
  Fintype.card_le_of_surjective _ (flagEncoding_surjective R s t n)

def flagMultiplicity {R s t n : ℕ} (F : OccurringFlags R s t n) : ℕ := by
  classical
  exact Fintype.card {p : Trace.OrthogonalPairs R s t n // flagEncoding p = F}

theorem count_eq_sum_flagMultiplicity (R s t n : ℕ) :
    Trace.orthogonalPairCount R s t n = ∑ F : OccurringFlags R s t n, flagMultiplicity F := by
  classical
  simpa only [flagMultiplicity, Trace.orthogonalPairCount, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] using
    (Fintype.sum_fiberwise (@flagEncoding R s t n) (fun _ => (1 : ℕ))).symm


theorem integerEmbedding_isEmbedding (n : ℕ) : Topology.IsEmbedding (integerEmbedding n) := by
  have hp : Topology.IsEmbedding (fun x : Fin n → ℤ => fun j => (x j : ℝ)) :=
    Topology.IsEmbedding.piMap (fun _ => Real.isClosedEmbedding_intCast.isEmbedding)
  exact (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.isEmbedding.comp hp

def embeddedLattice {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) : Submodule ℤ (Ambient n) :=
  L.map (integerEmbedding n)

instance embeddedLattice_discrete {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) :
    DiscreteTopology (embeddedLattice L) := by
  let f : L → Ambient n := fun x => integerEmbedding n x.val
  have hf : Topology.IsEmbedding f :=
    (integerEmbedding_isEmbedding n).comp Topology.IsEmbedding.subtypeVal
  have hrange : Set.range f = (embeddedLattice L : Set (Ambient n)) := by
    ext x
    simp [f, embeddedLattice]
  have hd : DiscreteTopology (Set.range f) := hf.toHomeomorph.discreteTopology
  rw [hrange] at hd
  exact hd

theorem span_int_image_eq {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) :
    Submodule.span ℤ (integerEmbedding n '' (L : Set (Fin n → ℤ))) = embeddedLattice L := by
  rw [← Submodule.map_span, Submodule.span_eq]
  rfl

theorem realSpan_rank_eq {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) :
    finrank ℝ (realSpan L) = finrank ℤ L := by
  have hd : DiscreteTopology (Submodule.span ℤ
      (integerEmbedding n '' (L : Set (Fin n → ℤ)))) := by
    rw [span_int_image_eq]
    infer_instance
  have h := Real.finrank_eq_int_finrank_of_discrete hd
  change finrank ℝ (realSpan L) = finrank ℤ (Submodule.span ℤ
    (integerEmbedding n '' (L : Set (Fin n → ℤ)))) at h
  rw [span_int_image_eq] at h
  exact h.trans (Submodule.equivMapOfInjective (integerEmbedding n)
    (integerEmbedding_injective n) L).finrank_eq.symm

theorem saturatedRowLattice_rank {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    finrank ℤ (saturatedRowLattice M) = rowRank M := by
  rw [← realSpan_rank_eq, realSpan_saturatedRowLattice]
  rfl



def rowLattice {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (Set.range M)

theorem realSpan_mono {n : ℕ} {L K : Submodule ℤ (Fin n → ℤ)} (h : L ≤ K) :
    realSpan L ≤ realSpan K := Submodule.span_mono (Set.image_mono h)

theorem rowLattice_le_saturated {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    rowLattice M ≤ saturatedRowLattice M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact row_mem_saturatedRowLattice M i

theorem realSpan_rowLattice {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    realSpan (rowLattice M) = rowSpace M := by
  apply le_antisymm
  · exact (realSpan_mono (rowLattice_le_saturated M)).trans_eq (realSpan_saturatedRowLattice M)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨M i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩

def realMatrix {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) : Matrix (Fin s) (Fin n) ℝ :=
  M.map Int.cast

theorem rowSpace_eq_map_real_rows {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    rowSpace M = (Submodule.span ℝ (Set.range (realMatrix M).row)).map
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem rowRank_eq_realMatrix_rank {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    rowRank M = (realMatrix M).rank := by
  rw [rowRank, rowSpace_eq_map_real_rows, LinearEquiv.finrank_map_eq,
    Matrix.rank_eq_finrank_span_row]

theorem rowRank_transpose {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    rowRank M.transpose = rowRank M := by
  rw [rowRank_eq_realMatrix_rank, rowRank_eq_realMatrix_rank]
  change (realMatrix M).transpose.rank = (realMatrix M).rank
  exact Matrix.rank_transpose _

theorem integer_range_rank {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    finrank ℤ M.mulVecLin.range = rowRank M := by
  rw [Matrix.range_mulVecLin]
  change finrank ℤ (rowLattice M.transpose) = _
  rw [← realSpan_rank_eq, realSpan_rowLattice]
  exact rowRank_transpose M

theorem integer_ker_eq_orthogonal_points {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    M.mulVecLin.ker = integerPoints ((rowSpace M)ᗮ) := by
  ext x
  change M.mulVec x = 0 ↔ integerEmbedding n x ∈ (rowSpace M)ᗮ
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
        obtain ⟨i, rfl⟩ := hv
        have hcoord := congrFun h i
        have heq : inner ℝ (rowVector M i) (integerEmbedding n x) = ((M.mulVec x) i : ℝ) := by
          simp [rowVector, integerEmbedding, EuclideanSpace.inner_toLp_toLp,
            Matrix.mulVec, dotProduct, mul_comm]
        rw [heq, hcoord]
        simp
    | zero => simp
    | add v w hv hw hv' hw' => simp only [inner_add_left, hv', hw', add_zero]
    | smul a v hv hv' => simp only [inner_smul_left, hv', mul_zero]
  · intro h
    funext i
    have heq := h (rowVector M i) (rowVector_mem_rowSpace M i)
    have hcoord : inner ℝ (rowVector M i) (integerEmbedding n x) = ((M.mulVec x) i : ℝ) := by
      simp [rowVector, integerEmbedding, EuclideanSpace.inner_toLp_toLp,
        Matrix.mulVec, dotProduct, mul_comm]
    rw [hcoord] at heq
    exact_mod_cast heq

theorem orthogonal_integerPoints_rank {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    finrank ℤ (integerPoints ((rowSpace M)ᗮ)) = n - rowRank M := by
  have hcard := M.mulVecLin.rank_range_add_rank_ker
  simp only [← Module.finrank_eq_rank] at hcard
  have h : finrank ℤ M.mulVecLin.range + finrank ℤ M.mulVecLin.ker =
      finrank ℤ (Fin n → ℤ) := by exact_mod_cast hcard
  rw [integer_range_rank, integer_ker_eq_orthogonal_points] at h
  simp only [Module.finrank_pi, Fintype.card_fin] at h
  omega

theorem realSpan_orthogonal_integerPoints {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    realSpan (integerPoints ((rowSpace M)ᗮ)) = (rowSpace M)ᗮ := by
  apply Submodule.eq_of_le_of_finrank_eq (realSpan_integerPoints_le _)
  rw [realSpan_rank_eq, orthogonal_integerPoints_rank]
  have h := (rowSpace M).finrank_add_finrank_orthogonal
  simp only [finrank_euclideanSpace_fin] at h
  dsimp [rowRank]
  omega



def integerOrthogonal {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) : Submodule ℤ (Fin n → ℤ) :=
  integerPoints ((realSpan L)ᗮ)

theorem integerOrthogonal_saturatedRowLattice {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    integerOrthogonal (saturatedRowLattice M) = integerPoints ((rowSpace M)ᗮ) := by
  rw [integerOrthogonal, realSpan_saturatedRowLattice]

theorem double_integerOrthogonal_saturatedRowLattice {s n : ℕ}
    (M : Matrix (Fin s) (Fin n) ℤ) :
    integerOrthogonal (integerOrthogonal (saturatedRowLattice M)) = saturatedRowLattice M := by
  rw [integerOrthogonal_saturatedRowLattice, integerOrthogonal,
    realSpan_orthogonal_integerPoints, Submodule.orthogonal_orthogonal]
  rfl

structure PrimitiveFlag (n : ℕ) where
  lower : Submodule ℤ (Fin n → ℤ)
  upper : Submodule ℤ (Fin n → ℤ)
  inclusion : lower ≤ upper
  lower_primitive : IsPrimitive lower
  upper_primitive : IsPrimitive upper

@[ext] theorem PrimitiveFlag.ext {n : ℕ} {F G : PrimitiveFlag n}
    (hlower : F.lower = G.lower) (hupper : F.upper = G.upper) : F = G := by
  cases F
  cases G
  cases hlower
  cases hupper
  rfl

def inducedIntegerFlag {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n) : PrimitiveFlag n where
  lower := integerPoints (matrixFlag p).lower
  upper := integerPoints (matrixFlag p).upper
  inclusion := matrixFlag_integer_inclusion p
  lower_primitive := (matrixFlag_primitive p).1
  upper_primitive := (matrixFlag_primitive p).2

theorem inducedIntegerFlag_lower {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n) :
    (inducedIntegerFlag p).lower = saturatedRowLattice (Trace.integerMatrix p.val.1) := rfl

theorem inducedIntegerFlag_upper {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n) :
    (inducedIntegerFlag p).upper = integerOrthogonal (saturatedRowLattice (Trace.integerMatrix p.val.2)) := by
  rw [integerOrthogonal_saturatedRowLattice]
  rfl

theorem inducedIntegerFlag_recovers_right {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n) :
    integerOrthogonal (inducedIntegerFlag p).upper = saturatedRowLattice (Trace.integerMatrix p.val.2) := by
  rw [inducedIntegerFlag_upper, double_integerOrthogonal_saturatedRowLattice]

theorem inducedIntegerFlag_lower_rank {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n) :
    finrank ℤ (inducedIntegerFlag p).lower = rowRank (Trace.integerMatrix p.val.1) :=
  saturatedRowLattice_rank _

theorem inducedIntegerFlag_upper_rank {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n) :
    finrank ℤ (inducedIntegerFlag p).upper = n - rowRank (Trace.integerMatrix p.val.2) :=
  orthogonal_integerPoints_rank _

theorem inducedIntegerFlag_eq_iff_lattices_eq {R s t n : ℕ} (p q : Trace.OrthogonalPairs R s t n) :
    inducedIntegerFlag p = inducedIntegerFlag q ↔
      saturatedRowLattice (Trace.integerMatrix p.val.1) =
        saturatedRowLattice (Trace.integerMatrix q.val.1) ∧
      saturatedRowLattice (Trace.integerMatrix p.val.2) =
        saturatedRowLattice (Trace.integerMatrix q.val.2) := by
  constructor
  · intro h
    constructor
    · exact congrArg PrimitiveFlag.lower h
    · simpa only [inducedIntegerFlag_recovers_right] using
        congrArg (fun F : PrimitiveFlag n => integerOrthogonal F.upper) h
  · rintro ⟨hU, hV⟩
    apply PrimitiveFlag.ext
    · exact hU
    · rw [inducedIntegerFlag_upper, inducedIntegerFlag_upper, hV]

abbrev RankedPairs (R s t n r u : ℕ) :=
  {p : Trace.OrthogonalPairs R s t n //
    rowRank (Trace.integerMatrix p.val.1) = r ∧ rowRank (Trace.integerMatrix p.val.2) = u}

def rankEncoding {R s t n : ℕ} (p : Trace.OrthogonalPairs R s t n) :
    Fin (s + 1) × Fin (t + 1) :=
  (⟨rowRank (Trace.integerMatrix p.val.1), Nat.lt_succ_of_le (rowRank_le _)⟩,
   ⟨rowRank (Trace.integerMatrix p.val.2), Nat.lt_succ_of_le (rowRank_le _)⟩)

theorem rankFiber_card_eq {R s t n : ℕ} (z : Fin (s + 1) × Fin (t + 1)) :
    Fintype.card {p : Trace.OrthogonalPairs R s t n // rankEncoding p = z} =
      Fintype.card (RankedPairs R s t n z.1.val z.2.val) := by
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  simp only [rankEncoding, Prod.ext_iff, Fin.ext_iff]

theorem count_eq_sum_rankedPairs (R s t n : ℕ) :
    Trace.orthogonalPairCount R s t n =
      ∑ z : Fin (s + 1) × Fin (t + 1), Fintype.card (RankedPairs R s t n z.1.val z.2.val) := by
  have h := (Fintype.sum_fiberwise (@rankEncoding R s t n) (fun _ => (1 : ℕ))).symm
  simpa only [Trace.orthogonalPairCount, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, rankFiber_card_eq] using h

abbrev RankedFlags (R s t n r u : ℕ) :=
  Set.range (fun p : RankedPairs R s t n r u => inducedIntegerFlag p.val)

instance rankedFlagsFintype (R s t n r u : ℕ) : Fintype (RankedFlags R s t n r u) :=
  Fintype.ofFinite _

def rankedFlagEncoding {R s t n r u : ℕ} (p : RankedPairs R s t n r u) :
    RankedFlags R s t n r u := ⟨inducedIntegerFlag p.val, ⟨p, rfl⟩⟩

def rankedFlagMultiplicity {R s t n r u : ℕ} (F : RankedFlags R s t n r u) : ℕ := by
  classical
  exact Fintype.card {p : RankedPairs R s t n r u // rankedFlagEncoding p = F}

theorem rankedPairs_card_eq_sum_flags (R s t n r u : ℕ) :
    Fintype.card (RankedPairs R s t n r u) =
      ∑ F : RankedFlags R s t n r u, rankedFlagMultiplicity F := by
  classical
  simpa only [rankedFlagMultiplicity, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
    (Fintype.sum_fiberwise (@rankedFlagEncoding R s t n r u) (fun _ => (1 : ℕ))).symm

theorem rankedFlag_ranks {R s t n r u : ℕ} (F : RankedFlags R s t n r u) :
    finrank ℤ F.val.lower = r ∧ finrank ℤ F.val.upper = n - u := by
  obtain ⟨p, hp⟩ := F.property
  rw [← hp, inducedIntegerFlag_lower_rank, inducedIntegerFlag_upper_rank, p.property.1, p.property.2]
  exact ⟨rfl, rfl⟩


def latticeInSpan {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) : Submodule ℤ (realSpan L) :=
  (embeddedLattice L).comap ((realSpan L).subtype.restrictScalars ℤ)

instance latticeInSpan_discrete {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) :
    DiscreteTopology (latticeInSpan L) := by
  let : DiscreteTopology (embeddedLattice L : Set (Ambient n)) := embeddedLattice_discrete L
  exact DiscreteTopology.preimage_of_continuous_injective
    (embeddedLattice L : Set (Ambient n)) continuous_subtype_val Subtype.val_injective

theorem realSpan_eq_span_embeddedLattice {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) :
    realSpan L = Submodule.span ℝ (embeddedLattice L : Set (Ambient n)) := by
  unfold realSpan embeddedLattice
  rw [Submodule.map_coe]

theorem latticeInSpan_image {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) :
    (realSpan L).subtype '' (latticeInSpan L : Set (realSpan L)) =
      (embeddedLattice L : Set (Ambient n)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · intro x hx
    have hmem : x ∈ realSpan L := by
      rw [realSpan_eq_span_embeddedLattice]
      exact Submodule.subset_span hx
    exact ⟨⟨x, hmem⟩, hx, rfl⟩

instance latticeInSpan_isZLattice {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) :
    IsZLattice ℝ (latticeInSpan L) where
  span_top := by
    apply Submodule.map_injective_of_injective
      (f := (realSpan L).subtype) Subtype.val_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, latticeInSpan_image,
      ← realSpan_eq_span_embeddedLattice]

/-- Euclidean covolume in the real span, the manuscript's lattice determinant. -/
def latticeDet {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) : ℝ :=
  ZLattice.covolume (latticeInSpan L)

theorem latticeDet_pos {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) : 0 < latticeDet L :=
  ZLattice.covolume_pos (latticeInSpan L) volume

theorem latticeDet_nonneg {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) : 0 ≤ latticeDet L :=
  (latticeDet_pos L).le



theorem orthonormal_fundamentalDomain_volume {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    volume.real (ZSpan.fundamentalDomain b.toBasis) = 1 := by
  rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped b.toBasis volume)]
  rw [measureReal_def]
  change (volume (parallelepiped b)).toReal = 1
  rw [b.volume_parallelepiped]
  norm_num

theorem latticeDet_sq_eq_gram {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (Fin n → ℤ)) (b : Basis ι ℤ (latticeInSpan L))
    (b₀ : OrthonormalBasis ι ℝ (realSpan L)) :
    latticeDet L ^ 2 = (Matrix.gram ℝ (fun i => (b i : realSpan L))).det := by
  rw [latticeDet, ZLattice.covolume_eq_det_mul_measureReal _ volume b b₀.toBasis,
    orthonormal_fundamentalDomain_volume, mul_one, sq_abs]
  rw [Matrix.gram_eq_conjTranspose_mul b₀, Matrix.det_mul, Matrix.det_conjTranspose]
  simp only [star_trivial, ← pow_two]
  congr 1

theorem lattice_gram_is_integer {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (Fin n → ℤ)) (b : Basis ι ℤ (latticeInSpan L)) :
    ∃ g : ℤ, (Matrix.gram ℝ (fun i => (b i : realSpan L))).det = (g : ℝ) := by
  have hint : ∀ i, ∃ v : Fin n → ℤ,
      integerEmbedding n v = ((b i : realSpan L) : Ambient n) := by
    intro i
    have hmem := (b i).property
    change ((b i : realSpan L) : Ambient n) ∈ embeddedLattice L at hmem
    obtain ⟨v, hv, heq⟩ := hmem
    exact ⟨v, heq⟩
  choose v hv using hint
  let G : Matrix ι ι ℤ := fun i j => ∑ k, v i k * v j k
  have hgram : Matrix.gram ℝ (fun i => (b i : realSpan L)) = G.map Int.cast := by
    ext i j
    change inner ℝ ((b i : realSpan L) : Ambient n) ((b j : realSpan L) : Ambient n) =
      ((∑ k, v i k * v j k : ℤ) : ℝ)
    rw [← hv i, ← hv j]
    simp [integerEmbedding, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]
  exact ⟨G.det, by rw [hgram, Int.cast_det]⟩

theorem latticeDet_sq_is_integer {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) :
    ∃ g : ℤ, latticeDet L ^ 2 = (g : ℝ) := by
  classical
  let b := Free.chooseBasis ℤ (latticeInSpan L)
  let ι := Free.ChooseBasisIndex ℤ (latticeInSpan L)
  let e : Fin (finrank ℝ (realSpan L)) ≃ ι :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ])
  let b₀ := (stdOrthonormalBasis ℝ (realSpan L)).reindex e
  rw [latticeDet_sq_eq_gram L b b₀]
  exact lattice_gram_is_integer L b

/-- Every integer lattice has determinant at least one, including the
zero-dimensional lattice. This is proved from the integer Gram determinant. -/
theorem latticeDet_ge_one {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) : 1 ≤ latticeDet L := by
  obtain ⟨g, hg⟩ := latticeDet_sq_is_integer L
  have hdet := latticeDet_pos L
  have hgpos : (0 : ℝ) < g := by nlinarith
  have hgint : 1 ≤ g := by exact_mod_cast hgpos
  have hgreal : (1 : ℝ) ≤ g := by exact_mod_cast hgint
  nlinarith



theorem covolume_antitone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L K : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology K] [IsZLattice ℝ K] (h : L ≤ K) :
    ZLattice.covolume K ≤ ZLattice.covolume L := by
  have hratio := ZLattice.covolume_div_covolume_eq_relIndex' L K h
  have hL := ZLattice.covolume_pos L volume
  have hK := ZLattice.covolume_pos K volume
  have hi : (0 : ℝ) < L.toAddSubgroup.relIndex K.toAddSubgroup := by
    rw [← hratio]
    exact div_pos hL hK
  have hinat : 1 ≤ L.toAddSubgroup.relIndex K.toAddSubgroup := by exact_mod_cast hi
  have hiReal : (1 : ℝ) ≤ L.toAddSubgroup.relIndex K.toAddSubgroup := by exact_mod_cast hinat
  rw [← hratio] at hiReal
  have := (le_div_iff₀ hK).mp hiReal
  simpa only [one_mul] using this

/-- View a lattice inside a specified real subspace. -/
def latticeIn {n : ℕ} (W : Submodule ℝ (Ambient n)) (L : Submodule ℤ (Fin n → ℤ)) :
    Submodule ℤ W := (embeddedLattice L).comap (W.subtype.restrictScalars ℤ)

instance latticeIn_discrete {n : ℕ} (W : Submodule ℝ (Ambient n))
    (L : Submodule ℤ (Fin n → ℤ)) : DiscreteTopology (latticeIn W L) := by
  let : DiscreteTopology (embeddedLattice L : Set (Ambient n)) := embeddedLattice_discrete L
  exact DiscreteTopology.preimage_of_continuous_injective
    (embeddedLattice L : Set (Ambient n)) continuous_subtype_val Subtype.val_injective

theorem latticeIn_isZLattice {n : ℕ} {W : Submodule ℝ (Ambient n)}
    {L : Submodule ℤ (Fin n → ℤ)} (h : realSpan L = W) : IsZLattice ℝ (latticeIn W L) := by
  subst W
  exact latticeInSpan_isZLattice L

theorem latticeDet_eq_covolume_in {n : ℕ} {W : Submodule ℝ (Ambient n)}
    {L : Submodule ℤ (Fin n → ℤ)} (h : realSpan L = W) :
    latticeDet L = ZLattice.covolume (latticeIn W L) := by
  subst W
  rfl

theorem latticeIn_mono {n : ℕ} (W : Submodule ℝ (Ambient n))
    {L K : Submodule ℤ (Fin n → ℤ)} (h : L ≤ K) : latticeIn W L ≤ latticeIn W K :=
  Submodule.comap_mono (Submodule.map_mono h)

/-- Enlarging an integer lattice while keeping its real span decreases its
determinant, as a consequence of the covolume/index identity. -/
theorem latticeDet_antitone_of_span_eq {n : ℕ} {L K : Submodule ℤ (Fin n → ℤ)}
    (h : L ≤ K) (hspan : realSpan L = realSpan K) : latticeDet K ≤ latticeDet L := by
  let : IsZLattice ℝ (latticeIn (realSpan K) L) := latticeIn_isZLattice hspan
  let : IsZLattice ℝ (latticeIn (realSpan K) K) := latticeIn_isZLattice rfl
  rw [latticeDet_eq_covolume_in hspan, latticeDet_eq_covolume_in (L := K) rfl]
  exact covolume_antitone _ _ (latticeIn_mono _ h)

theorem latticeDet_saturation_le {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ) :
    latticeDet (saturatedRowLattice M) ≤ latticeDet (rowLattice M) := by
  apply latticeDet_antitone_of_span_eq (rowLattice_le_saturated M)
  rw [realSpan_rowLattice, realSpan_saturatedRowLattice]



def latticeToSpan {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) : L →ₗ[ℤ] latticeInSpan L where
  toFun x := ⟨⟨integerEmbedding n x.val, Submodule.subset_span ⟨x.val, x.property, rfl⟩⟩,
    ⟨x.val, x.property, rfl⟩⟩
  map_add' x y := by ext j; simp
  map_smul' k x := by ext j; simp

theorem latticeToSpan_bijective {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) :
    Function.Bijective (latticeToSpan L) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply integerEmbedding_injective n
    exact congrArg (fun z : latticeInSpan L => ((z : realSpan L) : Ambient n)) h
  · intro y
    obtain ⟨x, hx, heq⟩ := y.property
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact heq

def latticeEquivInSpan {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) : L ≃ₗ[ℤ] latticeInSpan L :=
  LinearEquiv.ofBijective (latticeToSpan L) (latticeToSpan_bijective L)

theorem latticeDet_sq_eq_basis_gram {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (Fin n → ℤ)) (b : Basis ι ℤ L) :
    latticeDet L ^ 2 = (Matrix.gram ℝ (fun i => integerEmbedding n (b i).val)).det := by
  let e : Fin (finrank ℝ (realSpan L)) ≃ ι := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, realSpan_rank_eq, Module.finrank_eq_card_basis b])
  let b₀ := (stdOrthonormalBasis ℝ (realSpan L)).reindex e
  rw [latticeDet_sq_eq_gram L (b.map (latticeEquivInSpan L)) b₀]
  rfl

theorem realSpan_integerSpan {n : ℕ} {ι : Type*} (v : ι → Fin n → ℤ) :
    realSpan (Submodule.span ℤ (Set.range v)) =
      Submodule.span ℝ (Set.range (integerEmbedding n ∘ v)) := by
  rw [realSpan_eq_span_embeddedLattice, embeddedLattice, Submodule.map_span,
    ← Set.range_comp, Submodule.span_span_of_tower]

theorem latticeDet_sq_span_independent {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin n → ℤ) (hv : LinearIndependent ℤ v) :
    latticeDet (Submodule.span ℤ (Set.range v)) ^ 2 =
      (Matrix.gram ℝ (integerEmbedding n ∘ v)).det := by
  rw [latticeDet_sq_eq_basis_gram _ (Basis.span hv)]
  simp only [Basis.coe_span_apply]
  rfl

theorem abs_det_le_factorial_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {B : ℝ} (_hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * B ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i| ≤
        ∑ σ : Equiv.Perm ι, |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := by
      apply Finset.sum_le_sum
      intro σ hσ
      simp only [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul,
        Finset.abs_prod]
      calc
        ∏ i, |A (σ i) i| ≤ ∏ _i : ι, B :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hA (σ i) i)
        _ = B ^ Fintype.card ι := by simp
    _ = (Nat.factorial (Fintype.card ι) : ℝ) * B ^ Fintype.card ι := by
      simp [Fintype.card_perm]

theorem gram_entry_le_of_coordinate_bound {n : ℕ} {ι : Type*}
    (v : ι → Fin n → ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ i j, |(v i j : ℝ)| ≤ R) (i j : ι) :
    |Matrix.gram ℝ (integerEmbedding n ∘ v) i j| ≤ (n : ℝ) * R ^ 2 := by
  simp only [Matrix.gram_apply, Function.comp_apply]
  have heq : inner ℝ (integerEmbedding n (v i)) (integerEmbedding n (v j)) =
      ∑ k, (v i k : ℝ) * (v j k : ℝ) := by
    simp [integerEmbedding, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]
  rw [heq]
  calc
    |∑ k, (v i k : ℝ) * (v j k : ℝ)| ≤ ∑ k, |(v i k : ℝ) * (v j k : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, R ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul, pow_two]
      exact mul_le_mul (hv i k) (hv j k) (abs_nonneg _) hR
    _ = (n : ℝ) * R ^ 2 := by simp

theorem latticeDet_span_le_of_bound {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin n → ℤ) (hli : LinearIndependent ℤ v) {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ i j, |(v i j : ℝ)| ≤ R) :
    latticeDet (Submodule.span ℤ (Set.range v)) ≤
      (Nat.factorial (Fintype.card ι) : ℝ) * (n + 1 : ℝ) ^ Fintype.card ι * R ^ Fintype.card ι := by
  have hd := latticeDet_sq_span_independent v hli
  have habs := abs_det_le_factorial_mul_pow
    (Matrix.gram ℝ (integerEmbedding n ∘ v)) (by positivity : 0 ≤ (n : ℝ) * R ^ 2)
    (gram_entry_le_of_coordinate_bound v hR hv)
  have hdet := latticeDet_pos (Submodule.span ℤ (Set.range v))
  rw [← hd, abs_of_nonneg (sq_nonneg _)] at habs
  have hn : (n : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
  have hnp := pow_le_pow_left₀ (by positivity) hn (Fintype.card ι)
  have hfac : (1 : ℝ) ≤ Nat.factorial (Fintype.card ι) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card ι)
  have hfac₂ : (Nat.factorial (Fintype.card ι) : ℝ) ≤
      (Nat.factorial (Fintype.card ι) : ℝ) ^ 2 := by nlinarith
  have hprod := mul_le_mul hfac₂ hnp (by positivity)
    (by positivity : 0 ≤ (Nat.factorial (Fintype.card ι) : ℝ) ^ 2)
  have hfinal := mul_le_mul_of_nonneg_right hprod (pow_nonneg hR (2 * Fintype.card ι))
  apply (sq_le_sq₀ hdet.le (by positivity)).mp
  apply habs.trans
  convert hfinal using 1 <;> simp only [mul_pow, ← pow_mul] <;> ring

/-- Select independent rows and compare their lattice with its saturation.
The deliberately coarse constant is uniform in the row rank. -/
theorem latticeDet_saturatedRow_bound {s n : ℕ} (M : Matrix (Fin s) (Fin n) ℤ)
    {R : ℝ} (hR : 0 ≤ R) (hM : ∀ i j, |(M i j : ℝ)| ≤ R) :
    latticeDet (saturatedRowLattice M) ≤
      (Nat.factorial s : ℝ) * (n + 1 : ℝ) ^ s * R ^ rowRank M := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ (rowVector M)
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let v : κ → Fin n → ℤ := fun i => M (a i)
  let L := Submodule.span ℤ (Set.range v)
  have hliZ : LinearIndependent ℤ v :=
    LinearIndependent.of_comp (integerEmbedding n) (hli.restrict_scalars' ℤ)
  have hL : L ≤ saturatedRowLattice M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact row_mem_saturatedRowLattice M (a i)
  have hreal : realSpan L = realSpan (saturatedRowLattice M) := by
    rw [realSpan_saturatedRowLattice]
    exact (realSpan_integerSpan v).trans hspan
  have hcard : Fintype.card κ = rowRank M := by
    have h := finrank_span_eq_card hli
    rw [hspan] at h
    exact h.symm
  have hcardle : Fintype.card κ ≤ s := (Fintype.card_le_of_injective a ha).trans_eq (Fintype.card_fin s)
  have hfac : (Nat.factorial (Fintype.card κ) : ℝ) ≤ Nat.factorial s := by
    exact_mod_cast Nat.factorial_le hcardle
  have hnpow : (n + 1 : ℝ) ^ Fintype.card κ ≤ (n + 1 : ℝ) ^ s :=
    pow_le_pow_right₀ (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) hcardle
  have hc := mul_le_mul hfac hnpow (by positivity) (by positivity : 0 ≤ (Nat.factorial s : ℝ))
  calc
    latticeDet (saturatedRowLattice M) ≤ latticeDet L := latticeDet_antitone_of_span_eq hL hreal
    _ ≤ (Nat.factorial (Fintype.card κ) : ℝ) * (n + 1 : ℝ) ^ Fintype.card κ * R ^ Fintype.card κ :=
      latticeDet_span_le_of_bound v hliZ hR (fun i j => hM (a i) j)
    _ ≤ (Nat.factorial s : ℝ) * (n + 1 : ℝ) ^ s * R ^ Fintype.card κ :=
      mul_le_mul_of_nonneg_right hc (pow_nonneg hR _)
    _ = (Nat.factorial s : ℝ) * (n + 1 : ℝ) ^ s * R ^ rowRank M := by rw [hcard]

theorem boundedMatrix_latticeDet_bound {R s n : ℕ} (M : Trace.BoundedMatrix R s n) :
    latticeDet (saturatedRowLattice (Trace.integerMatrix M)) ≤
      (Nat.factorial s : ℝ) * (n + 1 : ℝ) ^ s * (R : ℝ) ^ rowRank (Trace.integerMatrix M) := by
  apply latticeDet_saturatedRow_bound _ (by positivity)
  intro i j
  have h := Finset.mem_Icc.mp (M i j).property
  change |((M i j).val : ℝ)| ≤ (R : ℝ)
  have hint : |(M i j).val| ≤ (R : ℤ) := abs_le.mpr h
  exact_mod_cast hint


end SimplexDensity.LatticeGeometry
