import SimplexDensity.LatticeDuality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Integral bases adapted to primitive flags

Two nested primitive sublattices admit a simultaneous integral basis extension.
The resulting integral change of basis proves transitivity on flags of fixed ranks.
No lattice-counting or mean-value estimate is used.
-/
noncomputable section
open scoped BigOperators Classical
open Module
namespace SimplexDensity.LatticeGeometry
set_option backward.isDefEq.respectTransparency false

section Splitting
variable {M : Type*} [AddCommGroup M] [Module ℤ M] [Module.Finite ℤ M]
attribute [-instance] AddCommGroup.toIntModule

/-- A torsion-free quotient of a finite integer module has a linear section. -/
def torsionFreeQuotientSection (L : Submodule ℤ M)
    [Module.IsTorsionFree ℤ (M ⧸ L)] : (M ⧸ L) →ₗ[ℤ] M :=
  (Module.projective_lifting_property L.mkQ LinearMap.id L.mkQ_surjective).choose

theorem torsionFreeQuotientSection_rightInverse (L : Submodule ℤ M)
    [Module.IsTorsionFree ℤ (M ⧸ L)] (x : M ⧸ L) :
    L.mkQ (torsionFreeQuotientSection L x) = x :=
  DFunLike.congr_fun
    (Module.projective_lifting_property L.mkQ LinearMap.id L.mkQ_surjective).choose_spec x

/-- Integral splitting for a submodule with torsion-free quotient. -/
def torsionFreeSplitEquiv (L : Submodule ℤ M)
    [Module.IsTorsionFree ℤ (M ⧸ L)] : (L × (M ⧸ L)) ≃ₗ[ℤ] M :=
  LinearEquiv.ofBijective (L.subtype.coprod (torsionFreeQuotientSection L)) (by
    have hs := torsionFreeQuotientSection_rightInverse L
    constructor
    · intro x y hxy
      have hq : x.2 = y.2 := by
        have h := congrArg L.mkQ hxy
        change L.mkQ (x.1.val + torsionFreeQuotientSection L x.2) =
          L.mkQ (y.1.val + torsionFreeQuotientSection L y.2) at h
        rw [map_add, map_add, hs, hs] at h
        simpa only [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr x.1.property,
          (Submodule.Quotient.mk_eq_zero L).mpr y.1.property, zero_add] using h
      apply Prod.ext ?_ hq
      apply Subtype.ext
      have h : x.1.val + torsionFreeQuotientSection L x.2 =
          y.1.val + torsionFreeQuotientSection L y.2 := hxy
      rw [hq] at h
      exact add_right_cancel h
    · intro x
      have hx : x - torsionFreeQuotientSection L (L.mkQ x) ∈ L := by
        apply (Submodule.Quotient.mk_eq_zero L).1
        change L.mkQ (x - torsionFreeQuotientSection L (L.mkQ x)) = 0
        rw [map_sub, hs, sub_self]
      refine ⟨(⟨x - torsionFreeQuotientSection L (L.mkQ x), hx⟩, L.mkQ x), ?_⟩
      change x - _ + _ = x
      exact sub_add_cancel _ _)

@[simp] theorem torsionFreeSplitEquiv_apply_zero (L : Submodule ℤ M)
    [Module.IsTorsionFree ℤ (M ⧸ L)] (x : L) :
    torsionFreeSplitEquiv L (x, 0) = x.val := by
  simp [torsionFreeSplitEquiv]

end Splitting

/-- Primitivity in the ambient lattice implies saturation inside every larger sublattice. -/
theorem primitive_inner_quotient_torsionFree {n : ℕ}
    (A B : Submodule ℤ (Fin n → ℤ)) (hA : IsPrimitive A) :
    Module.IsTorsionFree ℤ (B ⧸ A.comap B.subtype) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro k x hx
  by_cases hk : k = 0
  · exact Or.inl hk
  · right
    obtain ⟨v, rfl⟩ := (A.comap B.subtype).mkQ_surjective x
    apply (Submodule.Quotient.mk_eq_zero _).2
    have hv : k • v ∈ A.comap B.subtype := by
      apply (Submodule.Quotient.mk_eq_zero _).1
      simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_smul] using hx
    change k • v.val ∈ A at hv
    change v.val ∈ A
    rw [hA] at hv ⊢
    exact integerPoints_saturated (realSpan A) hk hv

/-- A chosen inner and quotient basis extends inside the second lattice. -/
def primitiveInnerBasis {n : ℕ} {ι κ : Type*}
    (A B : Submodule ℤ (Fin n → ℤ)) (hA : IsPrimitive A) (hAB : A ≤ B)
    (a : Basis ι ℤ A) (c : Basis κ ℤ (B ⧸ A.comap B.subtype)) : Basis (ι ⊕ κ) ℤ B := by
  letI := primitive_inner_quotient_torsionFree A B hA
  exact ((a.map (Submodule.comapSubtypeEquivOfLe hAB).symm).prod c).map
    (torsionFreeSplitEquiv (A.comap B.subtype))

@[simp] theorem primitiveInnerBasis_inl {n : ℕ} {ι κ : Type*}
    (A B : Submodule ℤ (Fin n → ℤ)) (hA : IsPrimitive A) (hAB : A ≤ B)
    (a : Basis ι ℤ A) (c : Basis κ ℤ (B ⧸ A.comap B.subtype)) (i : ι) :
    (primitiveInnerBasis A B hA hAB a c (.inl i)).val = (a i).val := by
  simp [primitiveInnerBasis]

/-- The three consecutive blocks are bases for the first lattice, the quotient
of the second by the first, and the quotient of the ambient lattice by the second. -/
def primitiveFlagBasis {n : ℕ} {ι κ ν : Type*}
    (A B : Submodule ℤ (Fin n → ℤ)) (hA : IsPrimitive A) (hB : IsPrimitive B)
    (hAB : A ≤ B) (a : Basis ι ℤ A) (c : Basis κ ℤ (B ⧸ A.comap B.subtype))
    (d : Basis ν ℤ ((Fin n → ℤ) ⧸ B)) : Basis ((ι ⊕ κ) ⊕ ν) ℤ (Fin n → ℤ) :=
  primitiveExtendedBasis B hB (primitiveInnerBasis A B hA hAB a c) d

@[simp] theorem primitiveFlagBasis_first {n : ℕ} {ι κ ν : Type*}
    (A B : Submodule ℤ (Fin n → ℤ)) (hA : IsPrimitive A) (hB : IsPrimitive B)
    (hAB : A ≤ B) (a : Basis ι ℤ A) (c : Basis κ ℤ (B ⧸ A.comap B.subtype))
    (d : Basis ν ℤ ((Fin n → ℤ) ⧸ B)) (i : ι) :
    primitiveFlagBasis A B hA hB hAB a c d (.inl (.inl i)) = (a i).val := by
  simp [primitiveFlagBasis]

end SimplexDensity.LatticeGeometry
namespace SimplexDensity.LatticeGeometry
set_option backward.isDefEq.respectTransparency false

theorem span_basis_subtype {n : ℕ} {ι : Type*}
    (L : Submodule ℤ (Fin n → ℤ)) (b : Basis ι ℤ L) :
    Submodule.span ℤ (Set.range fun i => (b i).val) = L := by
  have h := congrArg (Submodule.map L.subtype) b.span_eq
  simpa only [Submodule.map_span, ←Set.range_comp, Submodule.map_top,
    Submodule.range_subtype, Function.comp_def, Submodule.subtype_apply] using h

theorem primitiveFlagBasis_first_span {n : ℕ} {ι κ ν : Type*}
    (A B : Submodule ℤ (Fin n → ℤ)) (hA : IsPrimitive A) (hB : IsPrimitive B)
    (hAB : A ≤ B) (a : Basis ι ℤ A) (c : Basis κ ℤ (B ⧸ A.comap B.subtype))
    (d : Basis ν ℤ ((Fin n → ℤ) ⧸ B)) :
    Submodule.span ℤ (Set.range fun i : ι =>
      primitiveFlagBasis A B hA hB hAB a c d (.inl (.inl i))) = A := by
  simp only [primitiveFlagBasis_first]
  exact span_basis_subtype A a

theorem primitiveFlagBasis_second_span {n : ℕ} {ι κ ν : Type*}
    (A B : Submodule ℤ (Fin n → ℤ)) (hA : IsPrimitive A) (hB : IsPrimitive B)
    (hAB : A ≤ B) (a : Basis ι ℤ A) (c : Basis κ ℤ (B ⧸ A.comap B.subtype))
    (d : Basis ν ℤ ((Fin n → ℤ) ⧸ B)) :
    Submodule.span ℤ (Set.range fun i : ι ⊕ κ =>
      primitiveFlagBasis A B hA hB hAB a c d (.inl i)) = B := by
  simp only [primitiveFlagBasis, primitiveExtendedBasis_inl]
  exact span_basis_subtype B _

theorem primitive_inner_quotient_finrank {n : ℕ}
    (A B : Submodule ℤ (Fin n → ℤ)) (hAB : A ≤ B) :
    finrank ℤ (B ⧸ A.comap B.subtype) = finrank ℤ B - finrank ℤ A := by
  rw [Submodule.finrank_quotient,
    (Submodule.comapSubtypeEquivOfLe hAB).finrank_eq]

theorem primitive_outer_quotient_finrank {n : ℕ}
    (B : Submodule ℤ (Fin n → ℤ)) :
    finrank ℤ ((Fin n → ℤ) ⧸ B) = n - finrank ℤ B := by
  rw [Submodule.finrank_quotient]
  simp

/-- Existence of a basis whose first two blocks span exactly the prescribed flag. -/
theorem exists_primitiveFlagBasis {n r s : ℕ}
    (A B : Submodule ℤ (Fin n → ℤ)) (hA : IsPrimitive A) (hB : IsPrimitive B)
    (hAB : A ≤ B) (hr : finrank ℤ A = r) (hs : finrank ℤ B = s) :
    ∃ b : Basis ((Fin r ⊕ Fin (s-r)) ⊕ Fin (n-s)) ℤ (Fin n → ℤ),
      Submodule.span ℤ (Set.range fun i : Fin r => b (.inl (.inl i))) = A ∧
      Submodule.span ℤ (Set.range fun i : Fin r ⊕ Fin (s-r) => b (.inl i)) = B := by
  let := primitive_inner_quotient_torsionFree A B hA
  let := primitive_quotient_torsionFree B hB
  let a := finBasisOfFinrankEq ℤ A hr
  let c := finBasisOfFinrankEq ℤ (B ⧸ A.comap B.subtype)
    (by rw [primitive_inner_quotient_finrank A B hAB, hr, hs])
  let d := finBasisOfFinrankEq ℤ ((Fin n → ℤ) ⧸ B)
    (by rw [primitive_outer_quotient_finrank B, hs])
  exact ⟨primitiveFlagBasis A B hA hB hAB a c d,
    primitiveFlagBasis_first_span A B hA hB hAB a c d,
    primitiveFlagBasis_second_span A B hA hB hAB a c d⟩

/-- Integral linear automorphisms act transitively on primitive flags of fixed ranks. -/
theorem primitiveFlag_GL_transitive {n : ℕ}
    (A B A' B' : Submodule ℤ (Fin n → ℤ))
    (hA : IsPrimitive A) (hB : IsPrimitive B) (hA' : IsPrimitive A') (hB' : IsPrimitive B')
    (hAB : A ≤ B) (hAB' : A' ≤ B')
    (hr : finrank ℤ A = finrank ℤ A') (hs : finrank ℤ B = finrank ℤ B') :
    ∃ g : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ),
      A.map g.toLinearMap = A' ∧ B.map g.toLinearMap = B' := by
  obtain ⟨b, hbA, hbB⟩ := exists_primitiveFlagBasis A B hA hB hAB rfl rfl
  obtain ⟨b', hbA', hbB'⟩ := exists_primitiveFlagBasis A' B' hA' hB' hAB' hr.symm hs.symm
  let g := b.equiv b' (Equiv.refl _)
  refine ⟨g, ?_, ?_⟩
  · rw [←hbA, ←hbA', Submodule.map_span, ←Set.range_comp]
    congr 2
    funext i
    exact b.equiv_apply _ b' (Equiv.refl _)
  · rw [←hbB, ←hbB', Submodule.map_span, ←Set.range_comp]
    congr 2
    funext i
    exact b.equiv_apply _ b' (Equiv.refl _)
end SimplexDensity.LatticeGeometry
namespace SimplexDensity.LatticeGeometry
set_option backward.isDefEq.respectTransparency false

/-- Rescaling any family by integer units preserves its integral span. -/
theorem span_range_units_smul {n : ℕ} {ι : Type*} (v : ι → Fin n → ℤ) (w : ι → ℤˣ) :
    Submodule.span ℤ (Set.range fun i => w i • v i) = Submodule.span ℤ (Set.range v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.smul_mem _ (w i : ℤ) (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h := (Submodule.span ℤ (Set.range fun i => w i • v i)).smul_mem
      ((w i)⁻¹ : ℤˣ).val (Submodule.subset_span (Set.mem_range_self i))
    change v i ∈ Submodule.span ℤ (Set.range fun i => w i • v i)
    simpa only [←Units.smul_def, inv_smul_smul] using h

def basisUnitChange {n : ℕ} {ι : Type*} (b : Basis ι ℤ (Fin n → ℤ)) (w : ι → ℤˣ) :
    (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := b.equiv (b.unitsSMul w) (Equiv.refl ι)

@[simp] theorem basisUnitChange_apply {n : ℕ} {ι : Type*}
    (b : Basis ι ℤ (Fin n → ℤ)) (w : ι → ℤˣ) (i : ι) :
    basisUnitChange b w (b i) = w i • b i := by
  simp [basisUnitChange, Basis.unitsSMul_apply]

theorem basisUnitChange_det {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Basis ι ℤ (Fin n → ℤ)) (w : ι → ℤˣ) :
    LinearMap.det (basisUnitChange b w).toLinearMap = ∏ i, (w i : ℤ) := by
  rw [←LinearMap.det_toMatrix b]
  have h : LinearMap.toMatrix b b (basisUnitChange b w).toLinearMap =
      b.toMatrix (b.unitsSMul w) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply, basisUnitChange_apply,
      Basis.unitsSMul_apply]
  rw [h, Basis.toMatrix_unitsSMul, Matrix.det_diagonal]
  rfl

theorem basisUnitChange_map_span {n : ℕ} {ι κ : Type*}
    (b : Basis ι ℤ (Fin n → ℤ)) (w : ι → ℤˣ) (f : κ → ι) :
    (Submodule.span ℤ (Set.range fun i => b (f i))).map
      (basisUnitChange b w).toLinearMap = Submodule.span ℤ (Set.range fun i => b (f i)) := by
  rw [Submodule.map_span, ←Set.range_comp]
  have h : (basisUnitChange b w).toLinearMap ∘ (fun i => b (f i)) =
      fun i => w (f i) • b (f i) := by
    funext i
    exact basisUnitChange_apply b w (f i)
  rw [h]
  exact span_range_units_smul _ _

/-- Reversing one adapted basis vector preserves both members of the flag and
reverses the orientation of the ambient integer lattice. -/
theorem primitiveFlag_orientation_reversal {n : ℕ}
    (A B : Submodule ℤ (Fin n → ℤ)) (hA : IsPrimitive A) (hB : IsPrimitive B)
    (hAB : A ≤ B) (hr : 0 < finrank ℤ A) :
    ∃ g : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ),
      A.map g.toLinearMap = A ∧ B.map g.toLinearMap = B ∧
      LinearMap.det g.toLinearMap = -1 := by
  obtain ⟨b, hbA, hbB⟩ := exists_primitiveFlagBasis A B hA hB hAB rfl rfl
  let i₀ : (Fin (finrank ℤ A) ⊕ Fin (finrank ℤ B-finrank ℤ A)) ⊕
      Fin (n-finrank ℤ B) := .inl (.inl ⟨0,hr⟩)
  let w := fun i => if i=i₀ then (-1 : ℤˣ) else 1
  refine ⟨basisUnitChange b w, ?_, ?_, ?_⟩
  · simpa only [hbA] using basisUnitChange_map_span b w (fun i => Sum.inl (Sum.inl i))
  · simpa only [hbB] using basisUnitChange_map_span b w Sum.inl
  · rw [basisUnitChange_det]
    simp only [w, apply_ite (fun u : ℤˣ => u.val), Units.val_neg, Units.val_one]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- The special linear group also acts transitively on strict primitive flags. -/
theorem primitiveFlag_SL_linearEquiv_transitive {n : ℕ}
    (A B A' B' : Submodule ℤ (Fin n → ℤ))
    (hA : IsPrimitive A) (hB : IsPrimitive B) (hA' : IsPrimitive A') (hB' : IsPrimitive B')
    (hAB : A ≤ B) (hAB' : A' ≤ B')
    (hr : finrank ℤ A = finrank ℤ A') (hs : finrank ℤ B = finrank ℤ B')
    (hrpos : 0 < finrank ℤ A') :
    ∃ g : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ),
      A.map g.toLinearMap = A' ∧ B.map g.toLinearMap = B' ∧
      LinearMap.det g.toLinearMap = 1 := by
  obtain ⟨g,hgA,hgB⟩ := primitiveFlag_GL_transitive A B A' B' hA hB hA' hB' hAB hAB' hr hs
  have hdet : IsUnit (LinearMap.det g.toLinearMap) := by
    rw [←LinearEquiv.coe_det]
    exact (LinearEquiv.det g).isUnit
  rcases Int.isUnit_eq_one_or hdet with hg | hg
  · exact ⟨g,hgA,hgB,hg⟩
  · obtain ⟨e,heA,heB,he⟩ := primitiveFlag_orientation_reversal A' B' hA' hB' hAB' hrpos
    refine ⟨g.trans e, ?_, ?_, ?_⟩
    · change A.map (e.toLinearMap.comp g.toLinearMap) = A'
      rw [Submodule.map_comp,hgA,heA]
    · change B.map (e.toLinearMap.comp g.toLinearMap) = B'
      rw [Submodule.map_comp,hgB,heB]
    · change LinearMap.det (e.toLinearMap.comp g.toLinearMap) = 1
      rw [LinearMap.det_comp,he,hg]
      norm_num
end SimplexDensity.LatticeGeometry
namespace SimplexDensity.LatticeGeometry
set_option backward.isDefEq.respectTransparency false

/-- The determinant-one matrix associated to an integral linear equivalence. -/
def integerSLOfLinearEquiv {n : ℕ} (g : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
    (hg : LinearMap.det g.toLinearMap = 1) : Matrix.SpecialLinearGroup (Fin n) ℤ :=
  ⟨LinearMap.toMatrix' g.toLinearMap, by rw [LinearMap.det_toMatrix', hg]⟩

@[simp] theorem integerSLOfLinearEquiv_toLin' {n : ℕ}
    (g : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (hg : LinearMap.det g.toLinearMap = 1) :
    Matrix.SpecialLinearGroup.toLin' (integerSLOfLinearEquiv g hg) = g := by
  apply LinearEquiv.toLinearMap_injective
  exact Matrix.toLin'_toMatrix' g.toLinearMap

/-- Actual integer special-linear matrices transport any strict primitive flag
onto any other flag with the same two ranks. -/
theorem primitiveFlag_SL_transitive {n : ℕ}
    (A B A' B' : Submodule ℤ (Fin n → ℤ))
    (hA : IsPrimitive A) (hB : IsPrimitive B) (hA' : IsPrimitive A') (hB' : IsPrimitive B')
    (hAB : A ≤ B) (hAB' : A' ≤ B')
    (hr : finrank ℤ A = finrank ℤ A') (hs : finrank ℤ B = finrank ℤ B')
    (hrpos : 0 < finrank ℤ A') :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) ℤ,
      A.map (Matrix.SpecialLinearGroup.toLin' g).toLinearMap = A' ∧
      B.map (Matrix.SpecialLinearGroup.toLin' g).toLinearMap = B' := by
  obtain ⟨g,hgA,hgB,hg⟩ := primitiveFlag_SL_linearEquiv_transitive A B A' B'
    hA hB hA' hB' hAB hAB' hr hs hrpos
  exact ⟨integerSLOfLinearEquiv g hg, by simpa only [integerSLOfLinearEquiv_toLin'] using hgA,
    by simpa only [integerSLOfLinearEquiv_toLin'] using hgB⟩
end SimplexDensity.LatticeGeometry
