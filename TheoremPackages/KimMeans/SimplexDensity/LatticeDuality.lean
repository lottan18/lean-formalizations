import SimplexDensity.LatticeGeometry
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinants of primitive lattices and their integer orthogonal complements

All constructions take place in the integer coordinate lattice. Primitivity
makes the quotient torsion free, allowing an integer basis to be extended.
-/
noncomputable section
open scoped BigOperators
open Module
namespace SimplexDensity.LatticeGeometry

set_option backward.isDefEq.respectTransparency false

theorem primitive_quotient_torsionFree {n : ℕ} (L : Submodule ℤ (Fin n → ℤ))
    (hL : IsPrimitive L) : Module.IsTorsionFree ℤ ((Fin n → ℤ) ⧸ L) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro k x hx
  by_cases hk : k = 0
  · exact Or.inl hk
  · right
    obtain ⟨v, rfl⟩ := L.mkQ_surjective x
    apply (Submodule.Quotient.mk_eq_zero L).2
    have hv : k • v ∈ L := by
      apply (Submodule.Quotient.mk_eq_zero L).1
      simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_smul] using hx
    rw [hL] at hv ⊢
    exact integerPoints_saturated (realSpan L) hk hv

def primitiveQuotientSection {n : ℕ} (L : Submodule ℤ (Fin n → ℤ))
    (hL : IsPrimitive L) : ((Fin n → ℤ) ⧸ L) →ₗ[ℤ] (Fin n → ℤ) := by
  letI := primitive_quotient_torsionFree L hL
  exact (Module.projective_lifting_property L.mkQ LinearMap.id L.mkQ_surjective).choose

theorem primitiveQuotientSection_rightInverse {n : ℕ} (L : Submodule ℤ (Fin n → ℤ))
    (hL : IsPrimitive L) :
    L.mkQ.comp (primitiveQuotientSection L hL) = LinearMap.id := by
  letI := primitive_quotient_torsionFree L hL
  exact (Module.projective_lifting_property L.mkQ LinearMap.id L.mkQ_surjective).choose_spec

def primitiveSplitMap {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) (hL : IsPrimitive L) :
    (L × ((Fin n → ℤ) ⧸ L)) →ₗ[ℤ] (Fin n → ℤ) :=
  L.subtype.coprod (primitiveQuotientSection L hL)

theorem primitiveSplitMap_bijective {n : ℕ} (L : Submodule ℤ (Fin n → ℤ))
    (hL : IsPrimitive L) : Function.Bijective (primitiveSplitMap L hL) := by
  have hs (x : (Fin n → ℤ) ⧸ L) : L.mkQ (primitiveQuotientSection L hL x) = x :=
    DFunLike.congr_fun (primitiveQuotientSection_rightInverse L hL) x
  constructor
  · intro x y hxy
    have hq : x.2 = y.2 := by
      have h := congrArg L.mkQ hxy
      change L.mkQ (x.1.val + primitiveQuotientSection L hL x.2) =
        L.mkQ (y.1.val + primitiveQuotientSection L hL y.2) at h
      rw [map_add, map_add, hs, hs] at h
      simpa only [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr x.1.property,
        (Submodule.Quotient.mk_eq_zero L).mpr y.1.property, zero_add] using h
    apply Prod.ext ?_ hq
    apply Subtype.ext
    have h : x.1.val + primitiveQuotientSection L hL x.2 =
        y.1.val + primitiveQuotientSection L hL y.2 := hxy
    rw [hq] at h
    exact add_right_cancel h
  · intro x
    have hx : x - primitiveQuotientSection L hL (L.mkQ x) ∈ L := by
      apply (Submodule.Quotient.mk_eq_zero L).1
      change L.mkQ (x - primitiveQuotientSection L hL (L.mkQ x)) = 0
      rw [map_sub, hs, sub_self]
    refine ⟨(⟨x - primitiveQuotientSection L hL (L.mkQ x), hx⟩, L.mkQ x), ?_⟩
    change x - _ + _ = x
    exact sub_add_cancel _ _

def primitiveSplitEquiv {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) (hL : IsPrimitive L) :
    (L × ((Fin n → ℤ) ⧸ L)) ≃ₗ[ℤ] (Fin n → ℤ) :=
  LinearEquiv.ofBijective (primitiveSplitMap L hL) (primitiveSplitMap_bijective L hL)

end SimplexDensity.LatticeGeometry
noncomputable section
open scoped BigOperators
open Module
namespace SimplexDensity.LatticeGeometry
set_option backward.isDefEq.respectTransparency false

def primitiveExtendedBasis {n : ℕ} {ι κ : Type*}
    (L : Submodule ℤ (Fin n → ℤ)) (hL : IsPrimitive L)
    (b : Basis ι ℤ L) (c : Basis κ ℤ ((Fin n → ℤ) ⧸ L)) :
    Basis (ι ⊕ κ) ℤ (Fin n → ℤ) :=
  (b.prod c).map (primitiveSplitEquiv L hL)

@[simp] theorem primitiveExtendedBasis_inl {n : ℕ} {ι κ : Type*}
    (L : Submodule ℤ (Fin n → ℤ)) (hL : IsPrimitive L)
    (b : Basis ι ℤ L) (c : Basis κ ℤ ((Fin n → ℤ) ⧸ L)) (i : ι) :
    primitiveExtendedBasis L hL b c (.inl i) = (b i).val := by
  simp [primitiveExtendedBasis, primitiveSplitEquiv, primitiveSplitMap]

def integerDotDualEquiv (n : ℕ) : (Fin n → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ) :=
  (Pi.basisFun ℤ (Fin n)).toDualEquiv

theorem integerDotDualEquiv_apply (n : ℕ) (x y : Fin n → ℤ) :
    integerDotDualEquiv n x y = dotProduct x y := by
  have h : integerDotDualEquiv n x = dotProductBilin ℤ ℤ x := by
    apply (Pi.basisFun ℤ (Fin n)).ext
    intro i
    change (Pi.basisFun ℤ (Fin n)).toDual x (Pi.basisFun ℤ (Fin n) i) = _
    rw [Basis.toDual_apply_left]
    simp [Pi.basisFun_apply, dotProductBilin, dotProduct_single]
  exact DFunLike.congr_fun h y

def integerDualBasis {n : ℕ} {ι : Type*} [Fintype ι] (b : Basis ι ℤ (Fin n → ℤ)) :
    Basis ι ℤ (Fin n → ℤ) := by
  classical
  exact b.dualBasis.map (integerDotDualEquiv n).symm

theorem integerDualBasis_repr {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Basis ι ℤ (Fin n → ℤ)) (x : Fin n → ℤ) (i : ι) :
    (integerDualBasis b).repr x i = dotProduct x (b i) := by
  classical
  simp [integerDualBasis, Basis.map_repr, Basis.dualBasis_repr, integerDotDualEquiv_apply]

theorem dot_integerDualBasis_left {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Basis ι ℤ (Fin n → ℤ)) (x : Fin n → ℤ) (i : ι) :
    dotProduct (integerDualBasis b i) x = b.repr x i := by
  classical
  rw [← integerDotDualEquiv_apply]
  have h : integerDotDualEquiv n (integerDualBasis b i) = b.dualBasis i := by
    simp [integerDualBasis]
  rw [h, Basis.dualBasis_apply]

theorem integer_inner_eq {n : ℕ} (x y : Fin n → ℤ) :
    inner ℝ (integerEmbedding n x) (integerEmbedding n y) = ((dotProduct x y : ℤ) : ℝ) := by
  simp [integerEmbedding, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]

theorem mem_integerOrthogonal_iff {n : ℕ} (L : Submodule ℤ (Fin n → ℤ))
    (x : Fin n → ℤ) : x ∈ integerOrthogonal L ↔ ∀ y : L, dotProduct y.val x = 0 := by
  constructor
  · intro hx y
    have hy : integerEmbedding n y.val ∈ realSpan L :=
      Submodule.subset_span ⟨y.val, y.property, rfl⟩
    have h := (Submodule.mem_orthogonal (realSpan L) _).mp hx _ hy
    rw [integer_inner_eq] at h
    exact_mod_cast h
  · intro hx
    apply (Submodule.mem_orthogonal (realSpan L) _).mpr
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      rw [integer_inner_eq, hx ⟨v, hv⟩, Int.cast_zero]
    | zero => simp
    | add y z hy hz hy' hz' => simp [inner_add_left, hy', hz']
    | smul a y hy hy' => simp [inner_smul_left, hy']

theorem mem_integerOrthogonal_basis_iff {n : ℕ} {ι : Type*}
    (L : Submodule ℤ (Fin n → ℤ)) (b : Basis ι ℤ L) (x : Fin n → ℤ) :
    x ∈ integerOrthogonal L ↔ ∀ i, dotProduct (b i).val x = 0 := by
  rw [mem_integerOrthogonal_iff]
  refine ⟨fun h i => h (b i), ?_⟩
  intro h
  have hz : (dotProductBilin ℤ ℤ x).comp L.subtype = 0 := by
    apply b.ext
    intro i
    change dotProduct x (b i).val = 0
    rw [dotProduct_comm]
    exact h i
  intro y
  have := DFunLike.congr_fun hz y
  change dotProduct x y.val = 0 at this
  rwa [dotProduct_comm] at this

end SimplexDensity.LatticeGeometry
namespace SimplexDensity.LatticeGeometry
set_option backward.isDefEq.respectTransparency false

theorem mem_span_basis_right_iff {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Basis (ι ⊕ κ) ℤ (Fin n → ℤ)) (x : Fin n → ℤ) :
    x ∈ Submodule.span ℤ (Set.range (fun j : κ => b (.inr j))) ↔
      ∀ i : ι, b.repr x (.inl i) = 0 := by
  classical
  change x ∈ Submodule.span ℤ (Set.range (b ∘ Sum.inr)) ↔ _
  rw [Set.range_comp, b.mem_span_image]
  constructor
  · intro h i
    by_contra hi
    have hm := h (by simpa only [Finset.mem_coe, Finsupp.mem_support_iff] using hi)
    obtain ⟨j, hj⟩ := hm
    cases hj
  · intro h a ha
    cases a with
    | inl i =>
      have hi : b.repr x (.inl i) ≠ 0 := by simpa using ha
      exact (hi (h i)).elim
    | inr j => exact ⟨j, rfl⟩

theorem integerOrthogonal_eq_span_dual_right {n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] (L : Submodule ℤ (Fin n → ℤ)) (bL : Basis ι ℤ L)
    (b : Basis (ι ⊕ κ) ℤ (Fin n → ℤ)) (hb : ∀ i, b (.inl i) = (bL i).val) :
    integerOrthogonal L = Submodule.span ℤ
      (Set.range (fun j : κ => integerDualBasis b (.inr j))) := by
  ext x
  rw [mem_span_basis_right_iff, mem_integerOrthogonal_basis_iff L bL]
  simp only [integerDualBasis_repr, hb, dotProduct_comm]

def integerGram {n : ℕ} {ι : Type*} (v : ι → Fin n → ℤ) : Matrix ι ι ℤ :=
  fun i j => dotProduct (v i) (v j)

theorem integerGram_cast {n : ℕ} {ι : Type*} (v : ι → Fin n → ℤ) :
    (integerGram v).map (Int.castRingHom ℝ) = Matrix.gram ℝ (integerEmbedding n ∘ v) := by
  ext i j
  simp only [Matrix.map_apply, integerGram, Matrix.gram_apply, Function.comp_apply,
    integer_inner_eq]
  rfl

theorem integerGram_basis_eq {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Basis ι ℤ (Fin n → ℤ)) :
    integerGram b = (integerDualBasis b).toMatrix b := by
  ext i j
  simp [integerGram, Basis.toMatrix_apply, integerDualBasis_repr, dotProduct_comm]

theorem integerGram_dual_eq {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Basis ι ℤ (Fin n → ℤ)) :
    integerGram (integerDualBasis b) = b.toMatrix (integerDualBasis b) := by
  ext i j
  simp [integerGram, Basis.toMatrix_apply, dot_integerDualBasis_left]

theorem integerGram_mul_dual_eq_one {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (Fin n → ℤ)) :
    integerGram b * integerGram (integerDualBasis b) = 1 := by
  rw [integerGram_basis_eq, integerGram_dual_eq, Basis.toMatrix_mul_toMatrix_flip]

theorem gram_integerBasis_det_one {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (Fin n → ℤ)) :
    (Matrix.gram ℝ (integerEmbedding n ∘ b)).det = 1 := by
  have hh := congrArg Matrix.det (integerGram_mul_dual_eq_one b)
  rw [Matrix.det_mul, Matrix.det_one] at hh
  have hu : IsUnit (integerGram b).det := IsUnit.of_mul_eq_one _ hh
  have hp := (Matrix.posSemidef_gram ℝ (integerEmbedding n ∘ b)).det_nonneg
  rw [← integerGram_cast] at hp ⊢
  change 0 ≤ ((integerGram b).map (fun z => (z : ℝ))).det at hp
  change ((integerGram b).map (fun z => (z : ℝ))).det = 1
  rw [← Int.cast_det] at hp ⊢
  rcases Int.isUnit_eq_one_or hu with h | h
  · simp [h]
  · norm_num [h] at hp

end SimplexDensity.LatticeGeometry
noncomputable section
open scoped Matrix
namespace SimplexDensity.LatticeGeometry
set_option backward.isDefEq.respectTransparency false

theorem det_complementary_inverse_block {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (G H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (hGH : G * H = 1) (hdet : G.det = 1) (hA : IsUnit G.toBlocks₁₁.det) :
    H.toBlocks₂₂.det = G.toBlocks₁₁.det := by
  let A := G.toBlocks₁₁
  let B := G.toBlocks₁₂
  let C := G.toBlocks₂₁
  let D := G.toBlocks₂₂
  let F := Matrix.fromBlocks A B C D
  have hF : F = G := Matrix.fromBlocks_toBlocks G
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A hA
  letI : Invertible F := Matrix.invertibleOfIsUnitDet F (by rw [hF, hdet]; exact isUnit_one)
  letI := Matrix.invertibleOfFromBlocks₁₁Invertible A B C D
  have hH : H = ⅟F := by
    calc H = ⅟F * (F * H) := by rw [← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
         _ = ⅟F := by rw [show F * H = 1 by rw [hF, hGH], Matrix.mul_one]
  have hd : A.det * (D - C * ⅟A * B).det = 1 := by
    rw [← Matrix.det_fromBlocks₁₁]
    change F.det = 1
    rw [hF, hdet]
  letI := Matrix.detInvertibleOfInvertible (D - C * ⅟A * B)
  rw [hH, Matrix.invOf_fromBlocks₁₁_eq, Matrix.toBlocks_fromBlocks₂₂, Matrix.det_invOf]
  change ⅟(D - C * ⅟A * B).det = A.det
  exact invOf_eq_left_inv hd

end SimplexDensity.LatticeGeometry
noncomputable section
open scoped BigOperators Matrix
open Module
namespace SimplexDensity.LatticeGeometry
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
theorem latticeDet_integerOrthogonal_of_extendedBasis {n : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (L : Submodule ℤ (Fin n → ℤ)) (bL : Basis ι ℤ L)
    (b : Basis (ι ⊕ κ) ℤ (Fin n → ℤ)) (hb : ∀ i, b (.inl i) = (bL i).val) :
    latticeDet (integerOrthogonal L) = latticeDet L := by
  let G := Matrix.gram ℝ (integerEmbedding n ∘ b)
  let H := Matrix.gram ℝ (integerEmbedding n ∘ integerDualBasis b)
  have hGH : G * H = 1 := by
    have h := congrArg (fun M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ =>
      M.map (Int.castRingHom ℝ)) (integerGram_mul_dual_eq_one b)
    rw [Matrix.map_mul] at h
    simpa only [integerGram_cast, Matrix.map_one _ (map_zero _) (map_one _)] using h
  have hGdet : G.det = 1 := gram_integerBasis_det_one b
  have htop : G.toBlocks₁₁ = Matrix.gram ℝ (fun i => integerEmbedding n (bL i).val) := by
    ext i j
    change inner ℝ (integerEmbedding n (b (.inl i)))
      (integerEmbedding n (b (.inl j))) = _
    rw [hb, hb]
    rfl
  have hLsq : latticeDet L ^ 2 = G.toBlocks₁₁.det := by
    rw [htop]
    exact latticeDet_sq_eq_basis_gram L bL
  have hA : IsUnit G.toBlocks₁₁.det := by
    rw [← hLsq, isUnit_iff_ne_zero]
    exact pow_ne_zero _ (latticeDet_pos L).ne'
  have hO : latticeDet (integerOrthogonal L) ^ 2 = H.toBlocks₂₂.det := by
    rw [integerOrthogonal_eq_span_dual_right L bL b hb]
    have hd := (integerDualBasis b).linearIndependent.comp (Sum.inr : κ → ι ⊕ κ)
      Sum.inr_injective
    exact latticeDet_sq_span_independent (fun j : κ => integerDualBasis b (.inr j)) hd
  have hdet := det_complementary_inverse_block G H hGH hGdet hA
  nlinarith [latticeDet_nonneg L, latticeDet_nonneg (integerOrthogonal L)]

theorem latticeDet_integerOrthogonal {n : ℕ} (L : Submodule ℤ (Fin n → ℤ))
    (hL : IsPrimitive L) : latticeDet (integerOrthogonal L) = latticeDet L := by
  classical
  letI := primitive_quotient_torsionFree L hL
  let b := Free.chooseBasis ℤ L
  let c := Free.chooseBasis ℤ ((Fin n → ℤ) ⧸ L)
  exact latticeDet_integerOrthogonal_of_extendedBasis L b (primitiveExtendedBasis L hL b c)
    (primitiveExtendedBasis_inl L hL b c)

theorem latticeDet_integerOrthogonal_saturatedRowLattice {s n : ℕ}
    (M : Matrix (Fin s) (Fin n) ℤ) :
    latticeDet (integerOrthogonal (saturatedRowLattice M)) =
      latticeDet (saturatedRowLattice M) :=
  latticeDet_integerOrthogonal _ (saturatedRowLattice_primitive M)

end SimplexDensity.LatticeGeometry
