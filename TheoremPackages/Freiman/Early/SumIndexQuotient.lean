import Early.SumIndexCritical

/-! Quotienting by a critical subgroup gives at least 2q−1
sum classes, where q is the number of occupied classes. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Index
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U S X Y : Finset G}
variable {Q : Type} [AddCommGroup Q] [DecidableEq Q]
variable {H : Finset G} {f : G →+ Q}

theorem quotient_card (hf : ∀ g, f g = 0 ↔ g ∈ H) (T : Finset G) :
    (T+H).card = (T.image f).card * H.card := by
  have hm : Set.MapsTo f (↑(T+H)) (↑(T.image f)) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    exact mem_image.mpr ⟨x,hx,by rw [map_add,(hf _).mpr hy,add_zero]⟩
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_const_nat
  intro q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  have he : (T+H).filter (fun a => f a = f x) = {x}+H := by
    ext z
    constructor
    · intro hz
      have he := (mem_filter.mp hz).2
      exact mem_add.mpr ⟨_,mem_singleton_self _,z-x,(hf _).mp
        (by rw [map_sub,he,sub_self]),by abel⟩
    intro hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    rw [mem_singleton.mp ha]
    exact mem_filter.mpr ⟨mem_add.mpr ⟨x,hx,b,hb,rfl⟩,
      by rw [map_add,(hf _).mpr hb,add_zero]⟩
  rw [he,card_singleton_add]

theorem Critical.quotient [Fintype G] (hc : Critical S H)
    (hf : ∀ g, f g = 0 ↔ g ∈ H) (h0 : 0 ∈ S) (hG : Spans S univ)
    (hspace : 2*S.card + 1 ≤ (univ : Finset G).card) :
    2 ≤ (S.image f).card ∧
    2 * (S.image f).card ≤ (S.image f + S.image f).card + 1 := by
  have hlo := hc.lower
  have hpos : 0 < H.card := by omega
  constructor
  · obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬ S ⊆ H from
      fun h => hc.proper (Subset.antisymm (subset_univ _) (hG hc.toGroupSet h)))
    exact one_lt_card.mpr ⟨_,mem_image_of_mem f hx,_,mem_image_of_mem f h0,by
      rw [map_zero]; exact mt (hf _).mp hx'⟩
  have he : (univ : Finset G).card = (univ.image f).card * H.card := by
    rw [← quotient_card hf]
    congr 1
    exact Subset.antisymm (by rw [add_comm]; exact right_in_sum hc.zero _) (subset_univ _)
  have hy := quotient_card hf S
  have hz := quotient_card hf (S+S)
  rw [image_add,add_assoc] at hz
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_assoc,add_mul,one_mul,← hy,← hz]
  by_cases hp : (S+(S+H)).card + 2 ≤ (univ : Finset G).card
  · exact hc.gain hp
  have hholes := hc.holes
  have hfull : (univ.image f).card ≤ (S.image f + S.image f).card := by
    by_contra! hn
    have := Nat.mul_le_mul_right H.card (show
      (S.image f + S.image f).card + 1 ≤ (univ.image f).card from hn)
    rw [add_mul,one_mul] at this
    omega
  by_contra! hn
  have ht : (univ.image f).card + 2 ≤ 2*(S.image f).card := by
    by_contra! ht
    have := Nat.mul_le_mul_right H.card (show 2*(S.image f).card ≤
      (S.image f + S.image f).card + 1 by omega)
    rw [mul_assoc,add_mul,one_mul] at this
    omega
  have := Nat.mul_le_mul_right H.card ht
  rw [add_mul,mul_assoc] at this
  omega

end Early.SumProduct.Index
end
