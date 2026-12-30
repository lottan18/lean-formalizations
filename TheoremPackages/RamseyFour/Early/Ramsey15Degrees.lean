import Early.Ramsey62Basic

/-! In a triangle-free three-coloring of K₁₅ every vertex has degrees 4,5,5.
We keep track of the two intersections at the ends of an edge of a deficient color. -/
open Finset
namespace Early.Ramsey.FKR.Fifteen

abbrev W := Fin 15
abbrev Graph := W → W → D

def star (c : Graph) (x : W) (r : D) : Finset W :=
  univ.filter fun y => x ≠ y ∧ c x y = r

variable {c : Graph} {x y z : W} {r b g : D}

@[simp] lemma mem_star : y ∈ star c x r ↔ x ≠ y ∧ c x y = r := by simp [star]

lemma avoid (hc : Good c) (hy : y ∈ star c x r) (hz : z ∈ star c x r)
    (hne : y ≠ z) : c y z ≠ r := by
  obtain ⟨hxy,ey⟩ := mem_star.mp hy
  obtain ⟨hxz,ez⟩ := mem_star.mp hz
  exact fun e => hc.mono hxy hxz hne (ey.trans ez.symm) (ey.trans e.symm)

lemma colors : ∀ r b g : D, r ≠ b → r ≠ g → b ≠ g → ∀ t : D,
    t = r ∨ t = b ∨ t = g := by decide

lemma oth : ∀ r : D, ∃ b g : D, r ≠ b ∧ r ≠ g ∧ b ≠ g := by decide

lemma third : ∀ r b : D, r ≠ b → ∃ g : D, r ≠ g ∧ b ≠ g := by decide

lemma cross (hc : Good c) (hrb : r ≠ b) (x y : W) :
    (star c x r ∩ star c y b).card ≤ 2 := by
  obtain ⟨g,hrg,hbg⟩ := third r b hrb
  have same : ∀ {a d}, a ∈ star c x r ∩ star c y b → d ∈ star c x r ∩ star c y b →
      a ≠ d → c a d = g := by
    intro a d ha hd h
    obtain ⟨ha₁,ha₂⟩ := mem_inter.mp ha
    obtain ⟨hd₁,hd₂⟩ := mem_inter.mp hd
    exact ((colors r b g hrb hrg hbg _).resolve_left (avoid hc ha₁ hd₁ h)).resolve_left
      (avoid hc ha₂ hd₂ h)
  by_contra! hh
  obtain ⟨a,d,e,ha,hd,he,had,hae,hde⟩ := two_lt_card_iff.mp hh
  exact hc.mono had hae hde ((same ha hd had).trans (same ha he hae).symm)
    ((same ha hd had).trans (same hd he hde).symm)

lemma disj (h : r ≠ b) (c : Graph) (x : W) : Disjoint (star c x r) (star c x b) := by
  simp only [Finset.disjoint_left,mem_star]
  exact fun _ a d => h (a.2.symm.trans d.2)

lemma pieces (hc : Good c) (hrb : r ≠ b) (hrg : r ≠ g) (hbg : b ≠ g)
    (hy : y ∈ star c x r) :
    (star c x r).card =
      (star c x r ∩ star c y b).card + (star c x r ∩ star c y g).card + 1 := by
  have hs : star c x r = insert y ((star c x r ∩ star c y b) ∪
      (star c x r ∩ star c y g)) := by
    ext z
    simp only [mem_insert,mem_union,mem_inter]
    constructor
    · intro hz
      by_cases e : z = y
      · exact .inl e
      rcases (colors r b g hrb hrg hbg (c y z)).resolve_left (avoid hc hy hz (Ne.symm e)) with h | h
      · exact .inr (.inl ⟨hz,mem_star.mpr ⟨Ne.symm e,h⟩⟩)
      · exact .inr (.inr ⟨hz,mem_star.mpr ⟨Ne.symm e,h⟩⟩)
    · rintro (rfl|h|h)
      · exact hy
      · exact h.1
      · exact h.1
  calc
    _ = _ := congrArg Finset.card hs
    _ = _ := by
      rw [card_insert_of_notMem (by simp),
        card_union_of_disjoint ((disj hbg c y).mono inter_subset_right inter_subset_right)]

lemma five (hc : Good c) (x : W) (r : D) : (star c x r).card ≤ 5 := by
  obtain ⟨b,g,hrb,hrg,hbg⟩ := oth r
  rcases (star c x r).eq_empty_or_nonempty with he|⟨y,hy⟩
  · simp [he]
  have := pieces hc hrb hrg hbg hy
  have := cross hc hrb x y
  have := cross hc hrg x y
  omega

lemma total (c : Graph) (x : W) (hrb : r ≠ b) (hrg : r ≠ g) (hbg : b ≠ g) :
    (star c x r).card + (star c x b).card + (star c x g).card = 14 := by
  rw [← card_union_of_disjoint (disj hrb c x),
    ← card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨disj hrg c x,disj hbg c x⟩)]
  have e : star c x r ∪ star c x b ∪ star c x g = univ.erase x := by
    ext z
    simp only [mem_erase,mem_univ,mem_union,mem_star]
    have := colors r b g hrb hrg hbg (c x z)
    grind
  rw [e,card_erase_of_mem (mem_univ x)]
  simp [W]

lemma deficient (hc : Good c) (x : W) : ∃ r, (star c x r).card = 4 := by
  have := total (r:=0) (b:=1) (g:=2) c x (by decide) (by decide) (by decide)
  have := five hc x 0
  have := five hc x 1
  have := five hc x 2
  by_cases e : (star c x 0).card = 4
  · exact ⟨0,e⟩
  by_cases e' : (star c x 1).card = 4
  · exact ⟨1,e'⟩
  exact ⟨2,by omega⟩

lemma other_five (hc : Good c) (e : (star c x r).card = 4) (h : r ≠ b) :
    (star c x b).card = 5 := by
  obtain ⟨g,hrg,hbg⟩ := third r b h
  have := total c x h hrg hbg
  have := five hc x g
  have := five hc x b
  omega

lemma split_marks (hc : Good c) (hxy : y ∈ star c x r) (hy : (star c y r).card = 4) :
    ∃ b g, r ≠ b ∧ r ≠ g ∧ b ≠ g ∧ (star c x b ∩ star c y r).card = 1 ∧
      (star c x g ∩ star c y r).card = 2 := by
  obtain ⟨b,g,hrb,hrg,hbg⟩ := oth r
  have hyx : x ∈ star c y r :=
    mem_star.mpr ⟨(mem_star.mp hxy).1.symm,(hc.symm y x).trans (mem_star.mp hxy).2⟩
  have h := pieces hc hrb hrg hbg hyx
  rw [inter_comm _ (star c x b),inter_comm _ (star c x g)] at h
  have := cross hc hrb.symm x y
  have := cross hc hrg.symm x y
  by_cases e : (star c x b ∩ star c y r).card = 1
  · exact ⟨b,g,hrb,hrg,hbg,e,by omega⟩
  exact ⟨g,b,hrg,hrb,hbg.symm,by omega,by omega⟩

end Early.Ramsey.FKR.Fifteen
