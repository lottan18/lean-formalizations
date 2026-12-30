import Early.SumIndexCoordinate

/-! Fibers of the integer set above a quotient of the cyclic group. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Index
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U S X Y : Finset G}
variable {A : Finset ℕ} {g : ℕ →+ G} {M : ℕ}

def slice (g : ℕ →+ G) (A : Finset ℕ) (x : G) : Finset ℕ := A.filter (fun n => g n = x)

theorem slice_nonempty {x : G} (hx : x ∈ A.image g) : (slice g A x).Nonempty := by
  obtain ⟨b,hb,he⟩ := mem_image.mp hx
  exact ⟨b,mem_filter.mpr ⟨hb,he⟩⟩

theorem slice_sum (A : Finset ℕ) (g : ℕ →+ G) :
    (∑ x ∈ A.image g, (slice g A x).card) = A.card :=
  (card_eq_sum_card_fiberwise (f:=g) (s:=A) (t:=A.image g)
    (fun _ ha => mem_image_of_mem _ ha)).symm

theorem slice_add (g : ℕ →+ G) (A : Finset ℕ) (x y : G) :
    slice g A x + slice g A y ⊆ slice g (A+A) (x+y) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  obtain ⟨ha',he⟩ := mem_filter.mp ha
  obtain ⟨hb',he'⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_add.mpr ⟨_,ha',_,hb',rfl⟩,by rw [map_add,he,he']⟩

theorem slice_bound {x y : G} (hx : x ∈ A.image g) (hy : y ∈ A.image g) :
    (slice g A x).card + (slice g A y).card ≤ (slice g (A+A) (x+y)).card + 1 := by
  have := cauchy_davenport_add_of_linearOrder_isCancelAdd
    (slice_nonempty hx) (slice_nonempty hy)
  have := card_le_card (slice_add g A x y)
  omega

theorem slice_twice (hz : 0 ∈ A) (hu : M ∈ A) (hb : ∀ a ∈ A, a ≤ M) (hg : g M = 0)
    (x : G) (hne : x ≠ 0) : 2 * (slice g A x).card ≤ (slice g (A+A) x).card := by
  let X := slice g A x
  have hd : Disjoint X ({M}+X) := by
    apply disjoint_left.mpr
    intro a ha h'
    obtain ⟨b,hb',c,hc,rfl⟩ := mem_add.mp h'
    rw [mem_singleton.mp hb'] at ha
    have := hb _ (mem_filter.mp ha).1
    have he := (mem_filter.mp hc).2
    rw [show c = 0 by omega,map_zero] at he
    exact hne he.symm
  have h (a : ℕ) (ha : a ∈ A) (he : g a = 0) : {a}+X ⊆ slice g (A+A) x := by
    have hm : {a} ⊆ slice g A 0 := singleton_subset_iff.mpr (mem_filter.mpr ⟨ha,he⟩)
    have hsub := (add_subset_add hm (show X ⊆ slice g A x from Subset.rfl)).trans
      (slice_add g A 0 x)
    rwa [zero_add] at hsub
  have hs := h 0 hz (map_zero g)
  rw [singleton_zero,zero_add] at hs
  have := card_le_card (union_subset hs (h M hu hg))
  rw [card_union_of_disjoint hd,card_singleton_add,← two_mul] at this
  exact this

open Freiman
variable {H : Finset (ZMod M)} {f : ZMod M →+ G}

theorem slice_max (hb : ∀ a ∈ A, a ≤ M) (hf : ∀ g, f g = 0 ↔ g ∈ H)
    {x : G} (hx : x ∈ A.image (f.comp (red M))) :
    ((slice (f.comp (red M)) A x).erase M).card ≤ H.card := by
  let X := (slice (f.comp (red M)) A x).erase M
  obtain ⟨b,hb',he⟩ := mem_image.mp hx
  have hi : Set.InjOn (red M) (↑X) := by
    intro i hi j hj hij
    obtain ⟨hi',hi₁⟩ := mem_erase.mp hi
    obtain ⟨hj',hj₁⟩ := mem_erase.mp hj
    have hh := congrArg ZMod.val hij
    change (i : ZMod M).val = (j : ZMod M).val at hh
    rwa [ZMod.val_natCast_of_lt (lt_of_le_of_ne (hb i (mem_filter.mp hi₁).1) hi'),
      ZMod.val_natCast_of_lt (lt_of_le_of_ne (hb j (mem_filter.mp hj₁).1) hj')] at hh
  have hs : X.image (red M) ⊆ {red M b}+H := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have hh := (mem_filter.mp (mem_erase.mp ha).2).2
    refine mem_add.mpr ⟨_,mem_singleton_self _,red M a - red M b,(hf _).mp ?_,by abel⟩
    rw [map_sub]
    exact sub_eq_zero.mpr (hh.trans he.symm)
  have := card_le_card hs
  rwa [card_image_of_injOn hi,card_singleton_add] at this

end Early.SumProduct.Index
end
