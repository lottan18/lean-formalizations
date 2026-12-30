import Early.SumIndexGrowth

/-! The isoperimetric alternative. Either a generating shift
adds at most one element or a proper subgroup is 2-critical. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Index
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U S X Y : Finset G}
variable [Fintype G]

def Step (S : Finset G) : Prop :=
  ∃ d : G, Spans {0,d} univ ∧ (S ∪ ({d}+S)).card ≤ S.card + 1

structure Critical (S H : Finset G) : Prop extends GroupSet H where
  lower : 2 ≤ H.card
  proper : H ≠ univ
  holes : (S+H).card + 1 ≤ S.card + H.card
  gain : (S+(S+H)).card + 2 ≤ (univ : Finset G).card →
    2 * (S+H).card ≤ (S+(S+H)).card + H.card

theorem critical (hs : 2 ≤ S.card) (h0 : 0 ∈ S) (h : (S+S).card + 1 ≤ 2*S.card)
    (hspace : 2*S.card + 1 ≤ (univ : Finset G).card) :
    Step S ∨ ∃ H, Critical S H := by
  have hu : GroupSet (univ : Finset G) :=
    ⟨mem_univ _,fun _ _ => mem_univ _,fun _ => mem_univ _⟩
  have ha : Admissible univ S S := ⟨subset_univ _,hs,by omega⟩
  obtain ⟨X,hx,hz⟩ := atom hu h0 ha
  have hxg := hx.growth ha
  have hxk := hx.size
  have hxc : (S+X).card + 1 ≤ X.card + S.card := by omega
  have ht := hx.shape hu (subset_univ _) hz
  obtain ⟨H,hH,hsub,hgen⟩ := span X
  by_cases hp : H = univ
  · subst H
    have htwo : X.card = 2 := by
      by_contra hn
      rcases ht with hg|ht
      · have := card_le_card (hgen hg Subset.rfl)
        have := card_le_card (right_in_sum h0 X)
        have := hx.room hu (subset_univ _)
        omega
      have hh : Admissible univ X S := ⟨subset_univ _,hs,by rw [add_comm X S]; exact hx.space⟩
      have := ht.expansion hH hsub hz hgen (by omega) hh
      rw [add_comm X] at this
      omega
    have hex : ∃ d, X = {0,d} := by
      obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp htwo
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact ⟨_,rfl⟩
      exact ⟨a,by ext z; simp [or_comm]⟩
    obtain ⟨d,rfl⟩ := hex
    left
    refine ⟨d,hgen,?_⟩
    have he : S+({0,d} : Finset G) = S ∪ ({d}+S) := by
      rw [add_comm,show ({0,d}:Finset G) = {0} ∪ {d} from (singleton_union _ _).symm,
        union_add,singleton_zero,zero_add]
    rw [he] at hxc
    omega
  have hsat := saturate hH hsub hz hxk hgen ht hxc
  have := card_le_card hsub
  right
  refine ⟨H,hH,by omega,hp,by omega,?_⟩
  intro hspace'
  have := card_le_card (right_in_sum h0 H)
  have := hx.growth (Y:=S+H) ⟨subset_univ _,by omega,hspace'⟩
  omega

end Early.SumProduct.Index
end
