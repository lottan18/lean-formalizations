import Early.SumIndexSidon

/-! Saturating a 2-atom by its generated subgroup. If a coset
remains incomplete, its contribution to the boundary already
accounts for the entire possible growth. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Index
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U S X Y : Finset G}

omit [DecidableEq G] in
theorem span [Fintype G] (X : Finset G) :
    ∃ H : Finset G, GroupSet H ∧ X ⊆ H ∧ Spans X H := by
  classical
  let K := AddSubgroup.closure (↑X : Set G)
  let H := univ.filter fun g => g ∈ K
  have hh (g) : g ∈ H ↔ g ∈ K := by simp [H]
  refine ⟨H,⟨(hh _).mpr K.zero_mem,?_,?_⟩,fun _ hx =>
    (hh _).mpr (AddSubgroup.subset_closure hx),?_⟩
  · intro x y hx hy
    exact (hh _).mpr (K.add_mem ((hh _).mp hx) ((hh _).mp hy))
  · intro x hx
    exact (hh _).mpr (K.neg_mem ((hh _).mp hx))
  intro Y hy hxy x hx
  exact (AddSubgroup.closure_le hy.group).mpr hxy ((hh _).mp hx)

open Cslib.Combinatorics.Additive in
theorem Spans.invariant (hg : Spans X U) (h : X+S ⊆ S) : U+S ⊆ S := by
  intro y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
  have hs : S.Nonempty := ⟨b,hb⟩
  let K := sumsetStabilizer S
  have hk (a) : a ∈ K ↔ a ∈ AddAction.stabilizer G S :=
    mem_sumsetStabilizer_iff_mem_addActionStabilizer hs
  have hK : GroupSet K := ⟨(hk _).mpr (zero_mem _),
    fun h₁ h₂ => (hk _).mpr (add_mem ((hk _).mp h₁) ((hk _).mp h₂)),
    fun h' => (hk _).mpr (neg_mem ((hk _).mp h'))⟩
  have hx : X ⊆ K := fun _ hx => (mem_sumsetStabilizer_iff hs).mpr fun _ hy =>
    h (mem_add.mpr ⟨_,hx,_,hy,rfl⟩)
  exact (mem_sumsetStabilizer_iff hs).mp (hg hK hx ha) b hb

theorem GroupSet.miss (h : GroupSet U) (hx : X ⊆ U) (hy : Y ⊆ U) (hp : X+Y ≠ U) :
    X.card + Y.card ≤ U.card := by
  obtain ⟨d,hd,h'⟩ := not_subset.mp (show ¬U ⊆ X+Y from
    fun h₁ => hp (Subset.antisymm (h.sum hx hy) h₁))
  have hd' : Disjoint ({d}+(-X)) Y := by
    apply disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp h₁
    obtain ⟨x,hx',rfl⟩ := mem_neg.mp hb
    exact h' (mem_add.mpr ⟨x,hx',_,h₂,by rw [mem_singleton.mp ha]; abel⟩)
  have ht : -X ⊆ U := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_neg.mp ha
    exact h.neg (hx hb)
  have := card_le_card (union_subset (h.sum (singleton_subset_iff.mpr hd) ht) hy)
  rwa [card_union_of_disjoint hd',card_singleton_add,card_neg] at this

theorem growth (h : GroupSet U) (hx : X ⊆ U) (h0 : 0 ∈ X) (hk : 2 ≤ X.card)
    (hG : Spans X U) (ht : GroupSet X ∨ Thin X) (hy : Y ⊆ U) (hz : 0 ∈ Y)
    (hp : X+Y ≠ U) : X.card + Y.card ≤ (X+Y).card + 1 := by
  have hs : X ⊆ X+Y := by rw [add_comm]; exact right_in_sum hz X
  have := card_le_card hs
  by_cases hs' : Y.card < 2
  · omega
  have hi : Y.card < (X+Y).card := by
    by_contra! hh
    have hw := hG.invariant (eq_of_subset_of_card_le (right_in_sum h0 Y) hh).symm.subset
    rw [add_comm U Y] at hw
    exact hp (Subset.antisymm (h.sum hx hy)
      (((right_in_sum hz U).trans hw).trans (right_in_sum h0 Y)))
  by_cases hk' : X.card < 3
  · omega
  by_cases he : (X+Y).card+2 ≤ U.card
  · rcases ht with hx'|hx'
    · exact (hp (Subset.antisymm (h.sum hx hy) ((hG hx' Subset.rfl).trans hs))).elim
    have := hx'.expansion h hx h0 hG (by omega) (Y:=Y) ⟨hy,by omega,he⟩
    omega
  have := h.miss hx hy hp
  omega

theorem saturate_zero (h : GroupSet U) (hx : X ⊆ U) (h0 : 0 ∈ X)
    (hk : 2 ≤ X.card) (hG : Spans X U) (ht : GroupSet X ∨ Thin X)
    (hz : 0 ∈ S) (hp : ¬ U ⊆ X+S) (he : (X+S).card + 1 ≤ X.card + S.card) :
    (U+S).card + X.card ≤ (X+S).card + U.card := by
  let B := S ∩ U
  let V := S \ U
  have hb : B ⊆ U := inter_subset_right
  have hbe : B ⊆ S := inter_subset_left
  have hv : V ⊆ S := sdiff_subset
  have hj := h.sum hx hb
  have hsd : Disjoint U (X+V) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨a,ha,b,hb',rfl⟩ := mem_add.mp hy'
    exact (mem_sdiff.mp hb').2 (by simpa using h.add (h.neg (hx ha)) hy)
  have he' : B ∪ V = S := by
    ext x
    simp only [B,V,mem_union,mem_inter,mem_sdiff]
    tauto
  have hcard : B.card + V.card = S.card := by
    have hd : Disjoint B V := disjoint_left.mpr fun _ hm hn => (mem_sdiff.mp hn).2 (hb hm)
    rw [← card_union_of_disjoint hd,he']
  have hcount : (X+B).card + (X+V).card = (X+S).card := by
    rw [← card_union_of_disjoint (hsd.mono_left hj),← add_union,he']
  have := growth h hx h0 hk hG ht hb (mem_inter.mpr ⟨hz,h.zero⟩)
    (fun hh => hp (hh ▸ add_subset_add Subset.rfl hbe))
  have hvs := right_in_sum h0 V
  have := card_le_card hvs
  have hve := hG.invariant (eq_of_subset_of_card_le hvs (by omega)).symm.subset
  have hs : U+S ⊆ U ∪ V := by
    rw [← he',add_union]
    exact union_subset_union (h.sum Subset.rfl hb) hve
  have := (card_le_card hs).trans (card_union_le _ _)
  have := card_le_card (show X ⊆ X+B by
    rw [add_comm]; exact right_in_sum (mem_inter.mpr ⟨hz,h.zero⟩) X)
  omega

theorem saturate (h : GroupSet U) (hx : X ⊆ U) (h0 : 0 ∈ X)
    (hk : 2 ≤ X.card) (hG : Spans X U) (ht : GroupSet X ∨ Thin X)
    (he : (S+X).card + 1 ≤ X.card + S.card) :
    (S+U).card + X.card ≤ (S+X).card + U.card := by
  by_cases hh : S+U ⊆ S+X
  · exact Nat.add_le_add (card_le_card hh) (card_le_card hx)
  obtain ⟨x,ha,hn⟩ := not_subset.mp hh
  obtain ⟨a,ha',u,hu,rfl⟩ := mem_add.mp ha
  let V := {-a}+S
  have hz : 0 ∈ V := mem_add.mpr ⟨_,mem_singleton_self _,_,ha',neg_add_cancel _⟩
  have hp : ¬ U ⊆ X+V := by
    intro hv
    have hm := hv hu
    unfold V at hm
    rw [← add_assoc,add_comm X,add_assoc,add_comm X] at hm
    obtain ⟨b,hb,c,hc,heq⟩ := mem_add.mp hm
    apply hn
    simpa [← heq,mem_singleton.mp hb] using hc
  have hc (T : Finset G) : (T+V).card = (S+T).card := by
    unfold V
    rw [← add_assoc,add_comm T,add_assoc,card_singleton_add,add_comm T]
  have hv : V.card = S.card := card_singleton_add _ _
  simpa only [hc] using saturate_zero h hx h0 hk hG ht hz hp (by rw [hc,hv]; exact he)

end Early.SumProduct.Index
end
