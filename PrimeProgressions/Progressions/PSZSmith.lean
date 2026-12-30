import Progressions.PSZSplit
import Mathlib.LinearAlgebra.FreeModule.PID

open Module MeasureTheory Set
open scoped Classical
noncomputable section
namespace Progressions.PSZ
namespace Split
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

/-! The subgroup of compact directions need not be given by a subset
of the coordinate axes. Use Smith normal form, retaining the product
of the invariant factors as a common multiplier. -/

variable {H : Submodule ℤ R} {n : ℕ} (s : Basis.SmithNormalForm H ι n)
abbrev Extra := {j : ι // j ∉ Set.range s.f}

def projection : R →+ (Extra s → ℤ) where
  toFun x j := s.bM.equivFun x j.1
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def sectionMap : (Extra s → ℤ) →+ R where
  toFun v := s.bM.equivFun.symm (fun j => if h : j ∉ Set.range s.f then v ⟨j,h⟩ else 0)
  map_zero' := by
    apply s.bM.equivFun.injective
    ext j
    simp
  map_add' := by
    intro v w
    apply s.bM.equivFun.injective
    ext j
    simp only [LinearEquiv.apply_symm_apply,map_add,Pi.add_apply]
    split <;> simp

theorem section_right (v : Extra s → ℤ) : projection s (sectionMap s v) = v := by
  ext j
  simp only [projection,sectionMap,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    LinearEquiv.apply_symm_apply,dif_pos j.property]

theorem projection_zero {x : R} (h : x ∈ H) : projection s x = 0 := by
  let t := (projection s).toIntLinearMap.comp H.subtype
  have ht : t = 0 := by
    apply s.bN.ext
    intro i
    change projection s ↑(s.bN i) = 0
    rw [s.snf,map_zsmul]
    ext j
    have hn : s.f i ≠ j.val := fun h => j.2 ⟨i,h⟩
    simp [projection,hn]
  exact LinearMap.congr_fun ht ⟨x,h⟩

def indexMul : ℕ := (∏ i, s.a i).natAbs

omit [Fintype ι] in
theorem index_pos : 0 < indexMul s := by
  refine Int.natAbs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun i _ hi => ?_)
  apply s.bN.ne_zero i
  exact Subtype.ext (by rw [s.snf,hi,zero_smul]; rfl)

theorem index_mem {x : R} (hx : projection s x = 0) : indexMul s • x ∈ H := by
  rw [← s.bM.sum_repr x,Finset.smul_sum]
  refine Submodule.sum_mem H fun j _ => ?_
  by_cases h : j ∈ Set.range s.f
  · obtain ⟨i,rfl⟩ := h
    have hd : s.a i ∣ (indexMul s : ℤ) :=
      Int.dvd_natAbs.mpr (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    obtain ⟨z,hz⟩ := hd
    rw [smul_comm,← Nat.cast_smul_eq_nsmul ℤ,hz,mul_comm,mul_smul,← s.snf]
    exact H.smul_mem _ (H.smul_mem _ (s.bN i).property)
  · have he : s.bM.repr x j = 0 := congrFun hx ⟨j,h⟩
    rw [he,zero_smul,smul_zero]
    exact H.zero_mem


def ofSmith : Split R (Extra s → ℤ) where
  c := indexMul s • (AddMonoidHom.id R - (sectionMap s).comp (projection s))
  w := (indexMul s • sectionMap s).comp (projection s)
  i := indexMul s • sectionMap s
  proj := projection s
  sect := sectionMap s
  right := section_right s
  weak _ := rfl
  k := indexMul s
  pos := index_pos s
  span x := by
    simp only [AddMonoidHom.nsmul_apply,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply,smul_sub,sub_add_cancel]

theorem compact_mem (x : R) : (ofSmith s).c x ∈ H := by
  apply index_mem s
  simp only [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,AddMonoidHom.comp_apply,
    map_sub,section_right,sub_self]

theorem weak_not_mem (v : Extra s → ℤ) (hv : v ≠ 0) : (ofSmith s).i v ∉ H := by
  intro h
  have he := projection_zero s h
  change projection s (indexMul s • sectionMap s v) = 0 at he
  rw [map_nsmul,section_right] at he
  exact hv (nsmul_right_injective (index_pos s).ne' (he.trans (smul_zero _).symm))

/-- A finite-index splitting works for every subgroup, including a
subgroup with torsion in its quotient. -/
theorem exists_split [Module.Free ℤ R] [Module.Finite ℤ R] (H : Submodule ℤ R) :
    ∃ (J : Type) (_ : Fintype J) (L : Split R (J → ℤ)),
      (∀ x, L.c x ∈ H) ∧ (∀ g, g ≠ 0 → L.i g ∉ H) := by
  obtain ⟨n,s⟩ := H.smithNormalForm (Module.finBasis ℤ R)
  exact ⟨Extra s,inferInstance,ofSmith s,compact_mem s,weak_not_mem s⟩


/-- Parametrize all of H using the original lattice as domain. -/
def ontoSubgroup : R →ₗ[ℤ] H :=
  s.bN.equivFun.symm.toLinearMap.comp
    ({ toFun := fun x i => s.bM.equivFun x (s.f i)
       map_add' := by intros; ext; simp
       map_smul' := by intro a x; funext j; exact congrFun (map_smul s.bM.equivFun a x) (s.f j) } : R →ₗ[ℤ] (Fin n → ℤ))

theorem ontoSubgroup_surj : Function.Surjective (ontoSubgroup s) := by
  intro x
  obtain ⟨y,hy⟩ := s.bM.equivFun.surjective
    (Function.extend s.f (s.bN.equivFun x) 0)
  refine ⟨y,?_⟩
  apply s.bN.equivFun.injective
  change s.bN.equivFun (s.bN.equivFun.symm (fun i => s.bM.equivFun y (s.f i))) = _
  rw [LinearEquiv.apply_symm_apply,hy]
  ext i
  exact s.f.injective.extend_apply _ _ i

theorem parametrize [Module.Free ℤ R] [Module.Finite ℤ R] (H : Submodule ℤ R) :
    ∃ c : R →+ R, ∀ x, x ∈ H ↔ ∃ r, c r = x := by
  obtain ⟨n,s⟩ := H.smithNormalForm (Module.finBasis ℤ R)
  refine ⟨(H.subtype.comp (ontoSubgroup s)).toAddMonoidHom,fun x => ⟨fun hx => ?_,?_⟩⟩
  · obtain ⟨r,hr⟩ := ontoSubgroup_surj s ⟨x,hx⟩
    exact ⟨r,congrArg Subtype.val hr⟩
  · rintro ⟨r,rfl⟩
    exact (ontoSubgroup s r).property

end Split
end Progressions.PSZ

