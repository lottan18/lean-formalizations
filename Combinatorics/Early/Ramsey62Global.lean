import Early.Ramsey62Triple

/-! Kramer's global argument, Theorems 3.2–3.4. The local computations
are separated from the overlapping-neighborhood and degree arguments. -/

open Finset
namespace Early.Ramsey.FKR
variable {c : Host} {i a b g j : C} {x y u v : V}

lemma Shape.twisted_pair (s : Shape c i x y a b g) (h : Good c) :
    ∃ (j : C) (u v : V), Pair c j u v ∧ Twisted c j u := by
  let f (j : C) := (A c i x y).filter fun u => deg c j u = 16
  have hsub : A c i x y ⊆ f a ∪ f b := by
    intro u hu
    rcases s.full h hu with ha|hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,ha⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,hb⟩)
  have ht := (card_le_card hsub).trans (card_union_le _ _)
  rw [s.five] at ht
  have he : ∃ j, (j = a ∨ j = b) ∧ 2 < (f j).card := by
    by_cases ha : 2 < (f a).card
    · exact ⟨a,.inl rfl,ha⟩
    exact ⟨b,.inr rfl,by omega⟩
  obtain ⟨j,hj,hf⟩ := he
  have hn : ∃ u ∈ f j, ∃ v ∈ f j, u ≠ v ∧ c u v ≠ j := by
    by_contra! hn
    obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := two_lt_card.mp hf
    exact h.mono huv huw hvw ((hn u hu v hv huv).trans (hn u hu w hw huw).symm)
      ((hn u hu v hv huv).trans (hn v hv w hw hvw).symm)
  obtain ⟨u,hu,v,hv,huv,hne⟩ := hn
  obtain ⟨pu,fu⟩ := mem_filter.mp hu
  obtain ⟨pv,fv⟩ := mem_filter.mp hv
  obtain ⟨h₁,h₂⟩ := s.bridge j hj u pu v pv huv hne
  exact ⟨j,u,v,⟨huv,fu,fv,h₁⟩,h₂⟩

def Focus (c : Host) (i : C) (x y : V) (a b g : C) (u : V) : Prop :=
  ∀ j, j = a ∨ j = b → ∀ v ∈ A c i x y, u ≠ v → c u v ≠ j →
    ∃ z ∈ A c i x y, z ∈ A c j u v ∧ ∃ w ∈ A c j u v, z ≠ w ∧ c z w = g

lemma Focus.swap (f : Focus c i x y a b g u) : Focus c i x y b a g u :=
  fun j hj => f j hj.symm

lemma Shape.focus_neighbor (s : Shape c i x y a b g) (h : Good c) (hl : LocalLaw c)
    (hu : u ∈ A c i x y) (f : Focus c i x y a b g u) (ha : deg c a u = 16)
    (hv : v ∈ A c i x y) (hne : u ≠ v) (hc : c u v ≠ a) : deg c i v = 16 := by
  have hn : deg c a v ≠ 16 := by
    intro he
    have h3 := (s.bridge a (.inl rfl) u hu v hv hne hc).1
    have q : Pair c a u v := ⟨hne,ha,he,h3⟩
    obtain ⟨_,_,_,s'⟩ := hl q
    obtain ⟨z,hz,hz',w,hw,hzw,he'⟩ := f a (.inl rfl) v hv hne hc
    exact s.transport s' h hz hz' w hw hzw he'
  have ht := s.colors.total c v
  have hg := s.low v hv
  have ha' := h.deg_le a v
  have hb := h.deg_le b v
  have hi := h.deg_le i v
  omega

lemma Shape.focus_low (s : Shape c i x y a b g) (h : Good c) (hl : LocalLaw c)
    (p : Pair c i x y) (hu : u ∈ A c i x y) (f : Focus c i x y a b g u)
    (ha : deg c a u = 16) : deg c i u ≠ 16 := by
  intro hd
  let S := A c i x y
  have ht : (S ∩ N c a u).card ≤ 2 := by
    have hb := h.card_bound (S ∩ N c a u) {b} (by
      intro v hv w hw hvw
      obtain ⟨vp,vn⟩ := mem_inter.mp hv
      obtain ⟨wp,wn⟩ := mem_inter.mp hw
      exact mem_singleton.mpr ((s.edges v vp w wp hvw).resolve_left (h.avoid vn wn hvw)))
    rw [card_singleton] at hb
    exact hb
  have hsub : S ⊆ (S ∩ N c a u) ∪ S.filter (fun v => deg c i v = 16) := by
    intro v hv
    rcases eq_or_ne u v with rfl|hne
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,hd⟩)
    rcases eq_or_ne (c u v) a with hc|hc
    · exact mem_union_left _ (mem_inter.mpr ⟨hv,mem_N.mpr ⟨hne,hc⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hv,s.focus_neighbor h hl hu f ha hv hne hc⟩)
  have hh := (card_le_card hsub).trans (card_union_le _ _)
  have hs := s.at_most_two h hl p
  have hf : S.card = 5 := s.five
  change (S.filter fun v => deg c i v = 16).card ≤ 2 at hs
  omega

lemma Shape.exclude_twisted (s : Shape c i x y a b g) (h : Good c) (hl : LocalLaw c)
    (p : Pair c i x y) : ¬Twisted c i x := by
  intro ht
  obtain ⟨u,hu,hf⟩ := s.center ht
  have f : Focus c i x y a b g u := hf
  have hi : deg c i u ≠ 16 := by
    rcases s.full h hu with ha|hb
    · exact s.focus_low h hl p hu f ha
    · exact s.swap.focus_low h hl p hu f.swap hb
  have he := s.colors.total c u
  have hg := s.low u hu
  have ha' := h.deg_le a u
  have hb' := h.deg_le b u
  have hi' := h.deg_le i u
  have ha : deg c a u = 16 := by omega
  have hb : deg c b u = 16 := by omega
  have hsub : (A c i x y).erase u ⊆ (A c i x y).filter (fun v => deg c i v = 16) := by
    intro v hv
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    refine mem_filter.mpr ⟨hv,?_⟩
    by_cases hc : c u v = a
    · exact s.swap.focus_neighbor h hl hu f.swap hb hv hne.symm (hc ▸ s.colors.ab)
    exact s.focus_neighbor h hl hu f ha hv hne.symm hc
  have hle := (card_le_card hsub).trans (s.at_most_two h hl p)
  rw [card_erase_of_mem hu,s.five] at hle
  omega

theorem global_argument (h : Good c) (hl : LocalLaw c) : False := by
  obtain ⟨i,x,y,hxy,hx,hy,h3⟩ := h.large_overlap
  have p : Pair c i x y := ⟨hxy,hx,hy,h3⟩
  obtain ⟨_,_,_,s⟩ := hl p
  obtain ⟨j,u,v,q,t⟩ := s.twisted_pair h
  obtain ⟨_,_,_,s'⟩ := hl q
  exact s'.exclude_twisted h hl q t

end Early.Ramsey.FKR
