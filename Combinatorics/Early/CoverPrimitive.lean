import Early.CoverDelta
import Early.CoverAffine

/-! Delta-primitivity in Definition 2.8. The final example gives
a direct finite check of an additional nine-modulus support in Table 1.
Each entry of the second list is missed after deleting the
corresponding congruence. Its odd modulus 9 precludes doubling. -/
open Finset
namespace Early.Cover

def Primitive (k : ℕ) (S : System) :=
  ∀ T, Member (k-1) T → S ≠ delta T ∧ affine 1 1 S ≠ delta T

variable {S : System} {k : ℕ}

theorem primitive_of_odd (h : ∃ c ∈ S, ¬2 ∣ c.2) : Primitive k S := by
  obtain ⟨c,hc,ho⟩ := h
  intro T _
  have he (x : Class) (hx : x ∈ delta T) : 2 ∣ x.2 := by
    rcases mem_insert.mp hx with rfl|hx
    · exact dvd_rfl
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact dvd_mul_right _ _
  refine ⟨fun ht => ho (he c (ht ▸ hc)),fun ht => ?_⟩
  have hm : act 1 1 c ∈ affine 1 1 S := mem_image_of_mem _ hc
  rw [ht] at hm
  exact ho (he (act 1 1 c) hm)

def extra9 : System :=
  {(0,2),(1,4),(1,6),(0,9),(11,12),(3,18),(6,27),(15,54),(51,108)}

theorem extra9_member : Member 9 extra9 ∧ Primitive 9 extra9 := by
  have ht : Test extra9 108 9 2 := by
    unfold Test Valid high divides Covered
    decide +kernel
  obtain ⟨hv,hd,hk,_,hc⟩ := ht.spec (by decide)
  have h : ∀ c ∈ extra9, ∃ x ∈ [2,5,7,27,11,3,87,15,51], ¬ Covered (extra9.erase c) x := by
    unfold Covered
    decide +kernel
  refine ⟨⟨hv,hd,hk,hc,fun c hs h' => ?_⟩,primitive_of_odd ⟨(0,9),by decide,by decide⟩⟩
  obtain ⟨x,_,hx⟩ := h c hs
  exact hx (h' x)

end Early.Cover
