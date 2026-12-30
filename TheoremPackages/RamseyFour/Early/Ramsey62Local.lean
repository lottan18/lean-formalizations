import Early.Ramsey62Degrees

/-! The local conclusions used in Kramer's global argument. The two colors
on a five-point attaching set are kept unordered. -/

open Finset
namespace Early.Ramsey.FKR
variable {c : Host} {i a b g : C} {x y z u v : V}

def Fits (c : Host) (i : C) (x : V) (t : Bool) : Prop :=
  ∃ (f : ↥(N c i x) ↪ P) (p : D ↪ C), (∀ j, p j ≠ i) ∧
    ∀ z w : N c i x, z ≠ w → c z w = p (table t (f z) (f w))

def Twisted (c : Host) (i : C) (x : V) : Prop := ¬ Fits c i x false

structure Pair (c : Host) (i : C) (x y : V) : Prop where
  ne : x ≠ y
  fst : deg c i x = 16
  snd : deg c i y = 16
  three : 3 ≤ (A c i x y).card

structure Palette (a b g i : C) : Prop where
  ab : a ≠ b
  ag : a ≠ g
  ai : a ≠ i
  bg : b ≠ g
  bi : b ≠ i
  gi : g ≠ i

structure Shape (c : Host) (i : C) (x y : V) (a b g : C) : Prop where
  colors : Palette a b g i
  five : (A c i x y).card = 5
  edges : ∀ u ∈ A c i x y, ∀ v ∈ A c i x y, u ≠ v → c u v = a ∨ c u v = b
  low : ∀ u ∈ A c i x y, deg c g u ≤ 14
  bridge : ∀ j, j = a ∨ j = b → ∀ u ∈ A c i x y, ∀ v ∈ A c i x y, u ≠ v →
    c u v ≠ j → 3 ≤ (A c j u v).card ∧ Twisted c j u
  center : Twisted c i x → ∃ u ∈ A c i x y,
    ∀ j, j = a ∨ j = b → ∀ v ∈ A c i x y, u ≠ v → c u v ≠ j →
    ∃ z ∈ A c i x y, z ∈ A c j u v ∧ ∃ w ∈ A c j u v, z ≠ w ∧ c z w = g

def LocalLaw (c : Host) : Prop :=
  ∀ ⦃i x y⦄, Pair c i x y → ∃ a b g, Shape c i x y a b g

lemma Palette.total (p : Palette a b g i) (c : Host) (x : V) :
    deg c a x + deg c b x + deg c g x + deg c i x = 61 := by
  have he : (univ : Finset C) = {a,b,g,i} := by
    symm
    apply eq_univ_of_card
    simp [p.ab,p.ag,p.ai,p.bg,p.bi,p.gi,C]
  have ht := deg_sum c x
  rw [he] at ht
  simp [p.ab,p.ag,p.ai,p.bg,p.bi,p.gi] at ht
  omega

lemma Palette.swap (p : Palette a b g i) : Palette b a g i :=
  ⟨p.ab.symm,p.bg,p.bi,p.ag,p.ai,p.gi⟩

lemma Shape.swap (p : Shape c i x y a b g) : Shape c i x y b a g :=
  ⟨p.colors.swap,p.five,fun u hu v hv ne => (p.edges u hu v hv ne).symm,p.low,
    fun j hj => p.bridge j hj.symm, fun h => by
      obtain ⟨u,hu,he⟩ := p.center h
      exact ⟨u,hu,fun j hj => he j hj.symm⟩⟩

lemma Shape.full (s : Shape c i x y a b g) (h : Good c) (hu : u ∈ A c i x y) :
    deg c a u = 16 ∨ deg c b u = 16 := by
  have ht := s.colors.total c u
  have hg := s.low u hu
  have ha := h.deg_le a u
  have hb := h.deg_le b u
  have hi := h.deg_le i u
  omega

lemma Good.low_unique (h : Good c) (ha : deg c a x ≤ 14) (hb : deg c b x ≤ 14) : a = b := by
  by_contra hn
  have hb' : b ∈ (univ.erase a) := mem_erase.mpr ⟨Ne.symm hn,mem_univ _⟩
  have hsum := deg_sum c x
  rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add _ _ hb'] at hsum
  have ht := sum_le_sum (s:=(univ.erase a).erase b) fun j _ => h.deg_le j x
  rw [sum_const,smul_eq_mul,card_erase_of_mem hb',card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at ht
  omega

lemma Shape.avoid (p : Shape c i x y a b g) (hu : u ∈ A c i x y)
    (hv : v ∈ A c i x y) (hne : u ≠ v) : c u v ≠ g := by
  rcases p.edges u hu v hv hne with he|he
  · rw [he]; exact p.colors.ag
  · rw [he]; exact p.colors.bg

lemma LocalLaw.le_five (hl : LocalLaw c) (hu : deg c i u = 16)
    (hv : deg c i v = 16) (hne : u ≠ v) : (A c i u v).card ≤ 5 := by
  by_cases h : 3 ≤ (A c i u v).card
  · obtain ⟨_,_,_,s⟩ := hl (i:=i) (x:=u) (y:=v) ⟨hne,hu,hv,h⟩
    exact s.five.le
  omega

lemma Shape.transport (s : Shape c i x y a b g)
    {j a' b' g' : C} (s' : Shape c j u v a' b' g') (h : Good c)
    (hz : z ∈ A c i x y) (hz' : z ∈ A c j u v) :
    ∀ w ∈ A c j u v, z ≠ w → c z w ≠ g := by
  rw [h.low_unique (s.low z hz) (s'.low z hz')]
  exact fun _ hw ne => s'.avoid hz' hw ne

end Early.Ramsey.FKR
