import Early.SumIndexAtom

/-! A 2-atom containing zero is a subgroup or Sidon. A Sidon set with
at least three elements expands every admissible subset in its span. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Index
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U S X Y : Finset G}

def Thin (X : Finset G) : Prop :=
  ∀ d : G, d ≠ 0 → (X ∩ ({d}+X)).card ≤ 1

theorem Atom.shape (hx : Atom U S X) (h : GroupSet U) (hs : S ⊆ U) (hz : 0 ∈ X) :
    GroupSet X ∨ Thin X := by
  by_cases ht : Thin X
  · exact .inr ht
  unfold Thin at ht
  push Not at ht
  obtain ⟨d,hd,hi⟩ := ht
  have hdu : d ∈ U := by
    obtain ⟨x,hx'⟩ := card_pos.mp (lt_trans zero_lt_one hi)
    obtain ⟨hk,hl⟩ := mem_inter.mp hx'
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hl
    rw [mem_singleton.mp ha] at hk
    simpa using h.add (hx.sub hk) (h.neg (hx.sub hb))
  have he := hx.inter h hs hdu hi
  have hdx (x) (hx : x ∈ X) : d+x ∈ X := he.symm ▸
    (show d+x ∈ {d}+X from mem_add.mpr ⟨_,mem_singleton_self _,x,hx,rfl⟩)
  have hdx' : d ∈ X := by simpa using hdx 0 hz
  have hshift (x) (ha : x ∈ X) : X = {x}+X := by
    apply hx.inter h hs (hx.sub ha)
    have hm : {x,d+x} ⊆ X ∩ ({x}+X) := by
      apply insert_subset
      · exact mem_inter.mpr ⟨ha,mem_add.mpr ⟨_,mem_singleton_self _,_,hz,add_zero _⟩⟩
      exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hdx x ha,
        mem_add.mpr ⟨_,mem_singleton_self _,_,hdx',add_comm _ _⟩⟩)
    simpa [show x ≠ d+x by simpa [eq_comm] using hd] using card_le_card hm
  left
  refine ⟨hz,?_,?_⟩
  · intro a b ha hb
    rw [hshift a ha]
    exact mem_add.mpr ⟨_,mem_singleton_self _,_,hb,rfl⟩
  intro a ha
  have h0 : 0 ∈ {a}+X := (hshift a ha) ▸ hz
  obtain ⟨b,hb,c,hc,hec⟩ := mem_add.mp h0
  rw [mem_singleton.mp hb] at hec
  rwa [← eq_neg_of_add_eq_zero_right hec]

theorem Thin.overlap (hx : Thin X) {a b : G} (hne : b ≠ a) :
    (({a}+X) ∩ ({b}+X)).card ≤ 1 := by
  let V := ({a}+X) ∩ ({b}+X)
  have h : {-a}+V ⊆ X ∩ ({b-a}+X) := by
    intro z hz
    obtain ⟨g,hg,x,h',rfl⟩ := mem_add.mp hz
    rw [mem_singleton.mp hg]
    obtain ⟨h₁,h₂⟩ := mem_inter.mp h'
    obtain ⟨q,hq,u,hu,he⟩ := mem_add.mp h₁
    obtain ⟨r,hr,w,hw,hf⟩ := mem_add.mp h₂
    apply mem_inter.mpr
    constructor
    · simpa [← he,mem_singleton.mp hq] using hu
    exact mem_add.mpr ⟨_,mem_singleton_self _,_,hw,by rw [← hf,mem_singleton.mp hr]; abel⟩
  change V.card ≤ 1
  rw [← card_singleton_add (-a) V]
  exact (card_le_card h).trans (hx _ (sub_ne_zero.mpr hne))

theorem Thin.two (hx : Thin X) (hy : 2 ≤ Y.card) :
    2 * X.card ≤ (X+Y).card + 1 := by
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp hy
  have he := card_union_add_card_inter ({a}+X) ({b}+X)
  rw [card_singleton_add,card_singleton_add] at he
  have h : ({a}+X) ∪ ({b}+X) ⊆ Y+X := union_subset
    (add_subset_add (singleton_subset_iff.mpr ha) Subset.rfl)
    (add_subset_add (singleton_subset_iff.mpr hb) Subset.rfl)
  have := hx.overlap hne.symm
  have := card_le_card h
  rw [add_comm X Y]
  omega

theorem Thin.three (hx : Thin X) (hy : 3 ≤ Y.card) :
    3 * X.card ≤ (X+Y).card + 3 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Y.card by omega)
  have := card_erase_add_one ha
  obtain ⟨b,hb,c,hc,hne⟩ := one_lt_card.mp (show 1 < (Y.erase a).card by omega)
  obtain ⟨hba,hby⟩ := mem_erase.mp hb
  obtain ⟨hca,hcy⟩ := mem_erase.mp hc
  let A := {a}+X
  let B := {b}+X
  let C := {c}+X
  have h (y : G) (hy : y ∈ Y) : {y}+X ⊆ Y+X :=
    add_subset_add (singleton_subset_iff.mpr hy) Subset.rfl
  have hsub : A ∪ B ∪ C ⊆ Y+X := union_subset (union_subset (h _ ha) (h _ hby)) (h _ hcy)
  have h1 : (A ∩ B).card ≤ 1 := hx.overlap hba
  have h2 : (A ∩ C).card ≤ 1 := hx.overlap hca
  have h3 : (B ∩ C).card ≤ 1 := hx.overlap hne.symm
  have h4 := card_union_add_card_inter A B
  have h5 := card_union_add_card_inter (A ∪ B) C
  rw [union_inter_distrib_right] at h5
  have := card_union_le (A ∩ C) (B ∩ C)
  have := card_le_card hsub
  have : A.card = X.card := card_singleton_add _ _
  have : B.card = X.card := card_singleton_add _ _
  have : C.card = X.card := card_singleton_add _ _
  rw [add_comm X Y]
  omega

def Spans (S U : Finset G) : Prop := ∀ {Y}, GroupSet Y → S ⊆ Y → U ⊆ Y

theorem Thin.expansion (h : GroupSet U) (hs : S ⊆ U) (hz : 0 ∈ S)
    (hgen : Spans S U) (ht : Thin S) (hk : 3 ≤ S.card)
    (hy : Admissible U S Y) : S.card + Y.card ≤ (S+Y).card := by
  obtain ⟨X,hx,h0⟩ := atom h hz hy
  have hmin := hx.growth hy
  have := ht.two hx.size
  by_cases hlt : X.card < S.card
  · omega
  have hlarge : 3 ≤ X.card := by omega
  have := ht.three hlarge
  rcases hx.shape h hs h0 with hg|ht'
  · have he : ¬ S ⊆ X := by
      intro he
      have h₁ := card_le_card (hgen hg he)
      have h₂ := card_le_card (right_in_sum hz X)
      have := hx.space
      omega
    obtain ⟨a,ha,hax⟩ := not_subset.mp he
    have hd : Disjoint X ({a}+X) := by
      apply disjoint_left.mpr
      intro x h' h''
      obtain ⟨b,hb,y,hy',rfl⟩ := mem_add.mp h''
      rw [mem_singleton.mp hb] at h'
      exact hax (by simpa using hg.add h' (hg.neg hy'))
    have hs' : X ∪ ({a}+X) ⊆ S+X := union_subset (right_in_sum hz _)
      (add_subset_add (singleton_subset_iff.mpr ha) Subset.rfl)
    have he' := card_le_card hs'
    rw [card_union_of_disjoint hd,card_singleton_add] at he'
    omega
  have h' := ht'.two (Y:=S) (by omega)
  rw [add_comm X S] at h'
  omega

end Early.SumProduct.Index
end
