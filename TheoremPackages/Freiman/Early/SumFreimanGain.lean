import Early.SumFreimanLift

/-! Lift two fibers whose sum is in a coset missed by the endpoint sums. -/
open Finset Cslib.Combinatorics.Additive
open scoped Pointwise
namespace Early.SumProduct.Freiman
variable {G : Type} [AddCommGroup G] [DecidableEq G]

theorem gain {f : ℕ →+ G} {A D : Finset ℕ} {S : Finset G} (he : A.image f = S)
    (hd : D ⊆ A+A) (hf : ∀ a ∈ D, f a ∈ S)
    {x y : G} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x+y ∉ S + sumsetStabilizer (S+S)) :
    D.card + S.card ≤ (A+A).card + 1 := by
  let H := sumsetStabilizer (S+S)
  let X := fiber f A H x
  let Y := fiber f A H y
  let V := H.image (x+y + ·)
  have hs : S.Nonempty := ⟨x,hx⟩
  have ht : (S+S).Nonempty := ⟨x+y,mem_add.mpr ⟨x,hx,y,hy,rfl⟩⟩
  have hh (g : G) : g ∈ H ↔ g ∈ AddAction.stabilizer G (S+S) :=
    mem_sumsetStabilizer_iff_mem_addActionStabilizer ht
  have h0 : 0 ∈ H := (hh _).mpr (zero_mem _)
  have hV : Disjoint S V := by
    apply disjoint_left.mpr
    intro a ha hv
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
    exact hxy (mem_add.mpr ⟨_,ha,-g,(hh _).mpr (neg_mem ((hh _).mp hg)),by abel⟩)
  have hg (z : ℕ) (hz : z ∈ X + Y) : f z ∈ V := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨u,hu,hu'⟩ := mem_image.mp (mem_filter.mp ha).2
    obtain ⟨w,hw,hw'⟩ := mem_image.mp (mem_filter.mp hb).2
    refine mem_image.mpr ⟨u+w,(hh _).mpr (add_mem ((hh _).mp hu) ((hh _).mp hw)),?_⟩
    rw [map_add,←hu',←hw']
    abel
  have hj : Disjoint D (X + Y) :=
    disjoint_left.mpr fun a ha hb => disjoint_left.mp hV (hf _ ha) (hg _ hb)
  have hsub : D ∪ (X+Y) ⊆ A+A := by
    apply union_subset hd
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    exact mem_add.mpr ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,rfl⟩
  have hmap : ∀ z ∈ D ∪ (X+Y), f z ∈ S ∪ V := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact mem_union_left _ (hf _ h)
    exact mem_union_right _ (hg _ h)
  have hb := lift_card hsub hmap
  have hv : V.card = H.card := card_image_of_injective _ (add_right_injective _)
  rw [card_union_of_disjoint hj,image_sum,he,card_union_of_disjoint hV,hv] at hb
  obtain ⟨hX,h₁⟩ := dense (f := f) (A := A) h0 (x := x) (he.symm ▸ hx)
  obtain ⟨hY,h₂⟩ := dense (f := f) (A := A) h0 (x := y) (he.symm ▸ hy)
  rw [he] at h₁ h₂
  have ha := cauchy_davenport_add_of_linearOrder_isCancelAdd hX hY
  have hk := kneser_add_le hs hs
  unfold X Y H at *
  omega

end Early.SumProduct.Freiman
