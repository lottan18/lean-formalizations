import Early.Ramsey62K16Pentagon

/-! Coordinates for the three pentagons. The first is free.
The other two start at the two neighbors of A₀ in color zero. -/
open Finset
namespace Early.Ramsey.FKR.K16

variable {c : Coloring} {i j k : D} {x y : P}

structure Frame (c : Coloring) (x : P) where
  A : Pentagon c x 0 2 1
  B : Pentagon c x 1 2 0
  C : Pentagon c x 2 1 0
  ab0 : c (A.vertex 0) (B.vertex 0)=0
  ab1 : c (A.vertex 0) (B.vertex 1)=0
  ac0 : c (A.vertex 0) (C.vertex 0)=0
  ac1 : c (A.vertex 0) (C.vertex 1)=0

lemma first (h : Good c) (x : P) : Nonempty (Pentagon c x 0 2 1) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (nb c 0 x).card by rw [degree h]; decide)
  have h₂ := cross_degree h ha (show (0:D) ≠ 2 by decide)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (nb c 0 x ∩ nb c 2 a).card by omega)
  obtain ⟨hb,hb'⟩ := mem_inter.mp hb
  obtain ⟨hab,eab⟩ := mem_nb.mp hb'
  obtain ⟨p,_⟩ := anchored (k:=1) h (by decide) (by decide) (by decide) ha hb hab eab
  exact ⟨p⟩

lemma orient (h : Good c) (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0)
    (hy : y ∈ nb c 0 x) :
    ∃ p : Pentagon c x i j 0, c y (p.vertex 0)=0 ∧ c y (p.vertex 1)=0 := by
  have hc := cross_degree h (flip h hy) hi.symm
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (nb c 0 y ∩ nb c i x).card by omega)
  obtain ⟨ha',ha⟩ := mem_inter.mp ha
  obtain ⟨hb',hb⟩ := mem_inter.mp hb
  have he := other_color hi hij hj.symm (avoid h ha hb hab) (avoid h ha' hb' hab)
  obtain ⟨p,h₁,h₂⟩ := anchored h hij hi hj ha hb hab he
  exact ⟨p,h₁.symm ▸ (mem_nb.mp ha').2,h₂.symm ▸ (mem_nb.mp hb').2⟩

lemma framed (h : Good c) (x : P) : Nonempty (Frame c x) := by
  obtain ⟨A⟩ := first h x
  obtain ⟨B,hb,hb'⟩ := orient (i:=1) (j:=2) h (by decide) (by decide) (by decide) (A.mem 0)
  obtain ⟨C,hc,hc'⟩ := orient (i:=2) (j:=1) h (by decide) (by decide) (by decide) (A.mem 0)
  exact ⟨⟨A,B,C,hb,hb',hc,hc'⟩⟩

end Early.Ramsey.FKR.K16
