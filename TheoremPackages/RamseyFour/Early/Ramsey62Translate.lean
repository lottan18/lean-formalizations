import Early.Ramsey62Seeds

open Finset
namespace Early.Ramsey.FKR.Pairs
variable {t : Bool} {p q : K → P}

lemma hits_eq (hp : Function.Injective p) (q : K → P) :
    hits p q = (univ.image p ∩ univ.image q).card := by
  let l : List K := [0,1,2,3,4]
  have hl : ∀ i, i ∈ l := by decide
  have hn : l.Nodup := by decide
  unfold hits
  rw [← List.toFinset_card_of_nodup ((hn.map hp).filter _),List.toFinset_filter]
  congr 1
  ext x
  change x ∈ ((l.map p).toFinset.filter fun z => (l.map q).contains z = true) ↔ _
  simp [hl,List.mem_map]

lemma shifted (y : P) (p q : K → P) (t : Bool) (hp : Function.Injective p) :
    hits (originMap t y ∘ p) (originMap t y ∘ q) = hits p q := by
  have hi : Function.Injective (originMap t y) := fun _ _ h => (originMap_ok t y).1.2.1 _ _ h
  rw [hits_eq (hi.comp hp),hits_eq hp,←image_image,←image_image,←image_inter _ _ hi,
      card_image_of_injective _ hi]

lemma overlay_shift (y : P) (p q : K → P) (i j : K) (t : Bool) :
    overlay (originMap t y ∘ p) (originMap t y ∘ q) i j t = overlay p q i j t := by
  have hi : Function.Injective (originMap t y) := fun _ _ h => (originMap_ok t y).1.2.1 _ _ h
  simp only [overlay,Function.comp_apply,hi.eq_iff]
  split
  · rfl
  · rename_i e
    rw [(originMap_ok t y).1.2.2 _ _ e]
    rfl

end Early.Ramsey.FKR.Pairs
