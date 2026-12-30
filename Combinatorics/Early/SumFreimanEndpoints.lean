import Early.SumFreimanLift

/-! Reducing a normalized set modulo its diameter identifies precisely
the two endpoints. Sums with an endpoint already give 2k−1 integers. -/
open Finset Cslib.Combinatorics.Additive
open scoped Pointwise
namespace Early.SumProduct.Freiman
variable {M : ℕ} {A : Finset ℕ}

def red (M : ℕ) : ℕ →+ ZMod M := (Nat.castRingHom (ZMod M)).toAddMonoidHom

theorem image_card (hm : 0 < M) (hz : 0 ∈ A) (hu : M ∈ A)
    (hb : ∀ a ∈ A, a ≤ M) : (A.image (red M)).card + 1 = A.card := by
  have he : A.image (red M) = (A.erase M).image (red M) := by
    apply Subset.antisymm _ (image_mono _ (erase_subset _ _))
    intro z ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    by_cases h : a = M
    · subst a
      exact mem_image.mpr ⟨0,mem_erase.mpr ⟨hm.ne,hz⟩,
        (map_zero (red M)).trans (ZMod.natCast_self M).symm⟩
    exact mem_image_of_mem _ (mem_erase.mpr ⟨h,ha⟩)
  have hi : Set.InjOn (red M) (↑(A.erase M)) := by
    intro x hx y hy he
    obtain ⟨hx',hx⟩ := mem_erase.mp hx
    obtain ⟨hy',hy⟩ := mem_erase.mp hy
    have h := congrArg ZMod.val he
    change (x : ZMod M).val = (y : ZMod M).val at h
    rwa [ZMod.val_natCast_of_lt (lt_of_le_of_ne (hb x hx) hx'),
      ZMod.val_natCast_of_lt (lt_of_le_of_ne (hb y hy) hy')] at h
  rw [he,card_image_of_injOn hi,card_erase_add_one hu]

theorem endpoints (hz : 0 ∈ A) (hu : M ∈ A) (hb : ∀ a ∈ A, a ≤ M) :
    ∃ D ⊆ A+A, D.card + 1 = 2*A.card ∧
      ∀ a ∈ D, red M a ∈ A.image (red M) := by
  let T := (A.erase 0).image (M + ·)
  have hd : Disjoint A T := by
    apply disjoint_left.mpr
    intro a ha ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have := hb _ ha
    have := (mem_erase.mp hx).1
    omega
  refine ⟨A ∪ T,?_,?_,?_⟩
  · intro a h
    rcases mem_union.mp h with h|h
    · exact mem_add.mpr ⟨_,hz,_,h,zero_add _⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_add.mpr ⟨_,hu,_,(mem_erase.mp hx).2,rfl⟩
  · rw [card_union_of_disjoint hd,show T.card = (A.erase 0).card from
      card_image_of_injective _ (add_right_injective _),add_assoc,card_erase_add_one hz,two_mul]
  intro a h
  rcases mem_union.mp h with h|h
  · exact mem_image_of_mem _ h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rw [map_add,show red M M = 0 from ZMod.natCast_self M,zero_add]
  exact mem_image_of_mem _ (mem_erase.mp hx).2

end Early.SumProduct.Freiman
