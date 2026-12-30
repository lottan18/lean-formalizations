import Early.CoverPrinted

/-! Verification of the fifty supports printed for k = 8. -/
open Finset
namespace Early.Cover.Table

def printed8 : List (List ℕ) :=
  [[2,3,4,6,8,9,18,72],
   [2,3,4,6,8,9,36,72],
   [2,3,4,6,8,16,32,96],
   [2,3,4,6,8,18,36,72],
   [2,3,4,6,8,32,48,96],
   [2,3,4,6,9,18,24,72],
   [2,3,4,6,9,24,36,72],
   [2,3,4,6,16,24,32,96],
   [2,3,4,6,18,24,36,72],
   [2,3,4,6,24,32,48,96],
   [2,3,4,8,9,12,18,72],
   [2,3,4,8,9,12,36,72],
   [2,3,4,8,9,18,24,36],
   [2,3,4,8,9,18,24,72],
   [2,3,4,8,9,24,36,72],
   [2,3,4,8,12,16,32,96],
   [2,3,4,8,12,18,36,72],
   [2,3,4,8,12,32,48,96],
   [2,3,4,8,16,24,32,96],
   [2,3,4,8,16,32,48,96],
   [2,3,4,8,18,24,36,72],
   [2,3,4,8,24,32,48,96],
   [2,3,4,9,12,18,24,72],
   [2,3,4,9,12,24,36,72],
   [2,3,4,12,16,24,32,96],
   [2,3,4,12,18,24,36,72],
   [2,3,4,12,24,32,48,96],
   [2,3,6,8,9,12,18,72],
   [2,3,6,8,9,12,36,72],
   [2,3,6,8,9,18,24,36],
   [2,3,6,8,9,18,36,72],
   [2,3,6,8,12,16,32,96],
   [2,3,6,8,12,18,36,72],
   [2,3,6,8,12,32,48,96],
   [2,3,6,9,12,18,24,72],
   [2,3,6,9,12,24,36,72],
   [2,3,6,9,18,24,36,72],
   [2,3,6,12,16,24,32,96],
   [2,3,6,12,18,24,36,72],
   [2,3,6,12,24,32,48,96],
   [2,4,6,8,9,12,18,72],
   [2,4,6,8,9,12,36,72],
   [2,4,6,8,9,18,24,36],
   [2,4,6,8,9,18,24,72],
   [2,4,6,8,9,24,36,72],
   [2,4,6,9,12,18,24,72],
   [2,4,6,9,12,24,36,72],
   [2,4,8,9,12,18,24,36],
   [2,4,8,9,12,18,24,72],
   [2,4,8,9,12,24,36,72]]

def Supports (k : ℕ) (X : Finset ℕ) :=
  ∃ S, Member k S ∧ Primitive k S ∧ S.image Prod.snd = X

theorem raw_supports {k : ℕ} (hl : 5 ≤ k) (hk : k ≤ 10) (X : Finset ℕ) :
    Supports k X ↔ X ∈ (raw k).map support := by
  obtain ⟨_,hv,hu⟩ := raw_correct hl hk
  constructor
  · rintro ⟨S,hS,hp,rfl⟩
    obtain ⟨C,⟨hc,he⟩,_⟩ := hu _ hS hp
    exact List.mem_map.mpr ⟨C,hc,he.support.symm⟩
  · intro hx
    obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hx
    exact ⟨C.toFinset,(hv C hc).1,(hv C hc).2,rfl⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

private theorem eight_checked : ∀ C ∈ raw 8,
    (C.map Prod.snd).reverse ∈ printed8 := by decide +kernel

theorem printed_8 (X : Finset ℕ) :
    Supports 8 X ↔ ∃ l ∈ printed8, l.toFinset = X := by
  have he : ((raw 8).map support).toFinset = (printed8.map List.toFinset).toFinset := by
    apply eq_of_subset_of_card_le
    · intro U hu
      obtain ⟨C,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,eight_checked C hc,?_⟩)
      ext m
      simp [support]
    · have hc : count (combine 8 (candidates 8)) = (50,85) :=
        count_cons row_36_8 (count_cons row_48_8 (count_cons row_72_8 (count_cons row_96_8 (count_nil 8))))
      have hs := raw_census (k := 8) (by decide) (by decide)
      rw [raw,hs.keys,show (combine 8 (candidates 8)).length = 50 from congrArg Prod.fst hc]
      decide +kernel
  rw [raw_supports (by decide) (by decide),←List.mem_toFinset,he,List.mem_toFinset,List.mem_map]

theorem printed_8_multiplicities :
    ∀ g ∈ combine 8 (candidates 8), g.length = 1 ∨ g.length = 2 := by decide +kernel

end Early.Cover.Table
