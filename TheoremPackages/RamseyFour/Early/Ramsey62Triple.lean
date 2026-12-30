import Early.Ramsey62Local

/-! Kramer's global argument, Theorem 3.1. A five-point attaching set
contains at most two vertices full in the attaching color. -/

open Finset
namespace Early.Ramsey.FKR
variable {c : Host} {i a b g : C} {x y z u v w : V}

lemma union_three (s t r : Finset V) :
    s.card + t.card + r.card ≤ (s ∪ t ∪ r).card + (s ∩ t).card +
      (s ∩ r).card + (t ∩ r).card := by
  have hs := card_union_add_card_inter s t
  have ht := card_union_add_card_inter (s ∪ t) r
  rw [union_inter_distrib_right] at ht
  have hr := card_union_le (s ∩ r) (t ∩ r)
  omega

lemma Shape.common_three (s : Shape c i x y a b g) (h : Good c) (hl : LocalLaw c)
    (pu : u ∈ A c i x y) (pv : v ∈ A c i x y) (pw : w ∈ A c i x y)
    (fu : deg c i u = 16) (fv : deg c i v = 16) (fw : deg c i w = 16)
    (huw : u ≠ w) (hvw : v ≠ w) (p : Pair c i x y) :
    3 ≤ (A c i u v).card := by
  have hd (k) (hk : k ∈ A c i x y) : Disjoint (N c i x ∪ N c i y) (N c i k) :=
    disjoint_union_left.mpr
      ⟨h.disjoint (mem_inter.mp hk).1,h.disjoint (mem_inter.mp hk).2⟩
  have he := disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨hd _ pu,hd _ pv⟩,hd _ pw⟩
  have hb := ((N c i x ∪ N c i y) ∪ (N c i u ∪ N c i v ∪ N c i w)).card_le_univ
  rw [card_union_of_disjoint he,Fintype.card_fin] at hb
  have hc := card_union_add_card_inter (N c i x) (N c i y)
  have hf := s.five
  have hp := p.fst
  have hq := p.snd
  have hr := hl.le_five fu fw huw
  have hs := hl.le_five fv fw hvw
  have hu := union_three (N c i u) (N c i v) (N c i w)
  unfold deg at hp hq fu fv fw
  unfold A at hf hr hs ⊢
  omega

lemma Shape.disjoint_slices {j : C} (low : deg c j x ≤ 14) (s : Shape c i x y a b g) (h : Good c) (hl : LocalLaw c)
    (pu : u ∈ A c i x y) (pv : v ∈ A c i x y) (pw : w ∈ A c i x y)
    (fu : deg c i u = 16) (fv : deg c i v = 16) (fw : deg c i w = 16)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (p : Pair c i x y) :
    Disjoint (N c i u ∩ N c j x) (N c i v ∩ N c j x) := by
  have hp : Pair c i u v := ⟨huv,fu,fv,s.common_three h hl pu pv pw fu fv fw huw hvw p⟩
  obtain ⟨_,_,g',s'⟩ := hl hp
  have hx : x ∈ A c i u v :=
    mem_inter.mpr ⟨h.flip (mem_inter.mp pu).1,h.flip (mem_inter.mp pv).1⟩
  have he : j = g' := h.low_unique low (s'.low _ hx)
  refine disjoint_left.mpr fun z hz hz' => ?_
  have hz₁ := mem_N.mp (mem_inter.mp hz).2
  exact s'.avoid hx (mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp hz').1⟩)
    hz₁.1 (hz₁.2.trans he)

lemma Shape.at_most_two (s : Shape c i x y a b g) (h : Good c) (hl : LocalLaw c)
    (p : Pair c i x y) :
    ((A c i x y).filter fun u => deg c i u = 16).card ≤ 2 := by
  by_contra! ht
  obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := two_lt_card.mp ht
  obtain ⟨pu,fu⟩ := mem_filter.mp hu
  obtain ⟨pv,fv⟩ := mem_filter.mp hv
  obtain ⟨pw,fw⟩ := mem_filter.mp hw
  have hp : Pair c i u v := ⟨huv,fu,fv,s.common_three h hl pu pv pw fu fv fw huw hvw p⟩
  obtain ⟨_,_,j,s'⟩ := hl hp
  have low := s'.low x
    (mem_inter.mpr ⟨h.flip (mem_inter.mp pu).1,h.flip (mem_inter.mp pv).1⟩)
  have d₁ := s.disjoint_slices low h hl pu pv pw fu fv fw huv huw hvw p
  have d₂ := s.disjoint_slices low h hl pu pw pv fu fw fv huw huv hvw.symm p
  have d₃ := s.disjoint_slices low h hl pv pw pu fv fw fu hvw huv.symm huw.symm p
  have hsub : (N c i u ∩ N c j x) ∪ (N c i v ∩ N c j x) ∪ (N c i w ∩ N c j x)
      ⊆ N c j x := union_subset (union_subset inter_subset_right inter_subset_right)
        inter_subset_right
  have hb := card_le_card hsub
  have ine := s'.colors.gi.symm
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d₂,d₃⟩),card_union_of_disjoint d₁,
      h.cross_eq fu (h.flip (mem_inter.mp pu).1) ine,
      h.cross_eq fv (h.flip (mem_inter.mp pv).1) ine,
      h.cross_eq fw (h.flip (mem_inter.mp pw).1) ine] at hb
  unfold deg at low
  omega

end Early.Ramsey.FKR
