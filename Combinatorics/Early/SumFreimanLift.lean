import Early.CslibKneser
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

/-! Freiman's 3k−4 theorem. The endpoints of a normalized integer set
coincide in the cyclic quotient. If the quotient sumset is proper,
Kneser's theorem detects an additional coset whose lifts supply the
remaining sums. -/
open Finset Cslib.Combinatorics.Additive
open scoped Pointwise
namespace Early.SumProduct.Freiman
variable {G : Type} [AddCommGroup G] [DecidableEq G]

omit [AddCommGroup G] in
theorem lift_card {f : ℕ → G} {C D : Finset ℕ} {U : Finset G} (hd : D ⊆ C)
    (hf : ∀ a ∈ D, f a ∈ U) :
    D.card + (C.image f).card ≤ C.card + U.card := by
  have h : C.image f ⊆ U ∪ (C \ D).image f := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    by_cases hx : a ∈ D
    · exact mem_union_left _ (hf a hx)
    exact mem_union_right _ (mem_image.mpr ⟨a,mem_sdiff.mpr ⟨ha,hx⟩,rfl⟩)
  have he := (card_le_card h).trans (card_union_le _ _)
  have ht := @card_image_le ℕ G (C \ D) f _
  have := card_sdiff_add_card_eq_card hd
  omega

def fiber (f : ℕ → G) (A : Finset ℕ) (H : Finset G) (x : G) :=
  A.filter fun a => f a ∈ H.image (x + ·)

theorem dense {f : ℕ → G} {A : Finset ℕ} {H : Finset G} {x : G}
    (hz : (0:G) ∈ H) (hx : x ∈ A.image f) :
    (fiber f A H x).Nonempty ∧
    (A.image f).card + H.card ≤ (A.image f + H).card + (fiber f A H x).card := by
  let V := H.image (x + ·)
  have ha : A.image f ∪ V ⊆ A.image f + H := by
    intro a h
    rcases mem_union.mp h with h|h
    · exact mem_add.mpr ⟨_,h,_,hz,add_zero _⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact mem_add.mpr ⟨x,hx,b,hb,rfl⟩
  have ht : A.image f ∩ V ⊆ (fiber f A H x).image f := by
    intro a h
    obtain ⟨hf,h⟩ := mem_inter.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩,rfl⟩
  constructor
  · obtain ⟨a,ha,e⟩ := mem_image.mp hx
    exact ⟨a,mem_filter.mpr ⟨ha,mem_image.mpr ⟨0,hz,by rw [add_zero,e]⟩⟩⟩
  have he := (card_le_card ht).trans card_image_le
  have hv : V.card = H.card := card_image_of_injective _ (add_right_injective _)
  have := card_union_add_card_inter (A.image f) V
  have := card_le_card ha
  omega

theorem image_sum (f : ℕ →+ G) (A : Finset ℕ) :
    (A+A).image f = A.image f + A.image f := by
  ext x
  constructor
  · intro h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hn
    exact mem_add.mpr ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,(map_add f a b).symm⟩
  intro h
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨a+b,mem_add.mpr ⟨a,ha,b,hb,rfl⟩,map_add f a b⟩

end Early.SumProduct.Freiman
