import Progressions.PSZMixRank
/-!
A finite polynomial van der Waerden theorem. The coefficient ring can be a
product of copies of ℤ, so a single polynomial records an entire vector.
Following Bergelson and Leibman §1 we use PET on the leading terms; the
inner induction counts distinct colors seen from one common base point.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Progressions.PSZ.Color
open Mix

variable {R : Type} [CommRing R] {D : ℕ}

/-- Normalized Taylor translates by the finitely many previously used times. -/
def enlarge (s : Finset R[X]) (T : Finset ℕ) : Finset R[X] :=
  s ∪ (s ×ˢ T).image (fun v => Mix.shift (v.2 : R) v.1)

variable {s : Finset R[X]} (T : Finset ℕ)

lemma enlarged (hs : proper s D) : proper (enlarge s T) D := by
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · exact hs p hp
  obtain ⟨⟨q,t⟩,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨_,hd,hD⟩ := hs _ (mem_product.mp hq).1
  change (Mix.shift (t:R) q).coeff 0 = 0 ∧ 0 < (Mix.shift (t:R) q).natDegree ∧
    (Mix.shift (t:R) q).natDegree ≤ D
  rw [shift_zero_coeff,shift_deg _ hd]
  exact ⟨rfl,hd,hD⟩

lemma same_rank (hs : proper s D) : rank (enlarge s T) D = rank s D := by
  have leq (j : ℕ) : level (enlarge s T) j = level s j := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      rcases mem_union.mp hp with hp|hp
      · exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,he⟩,rfl⟩
      obtain ⟨⟨q,t⟩,hq,rfl⟩ := mem_image.mp hp
      have hq' := (mem_product.mp hq).1
      have hd := (hs _ hq').2.1
      change (Mix.shift (t:R) q).natDegree = j at he
      rw [shift_deg _ hd] at he
      subst j
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq',rfl⟩,(shift_top _ hd).symm⟩
    intro hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_union_left _ hp,he⟩,rfl⟩
  funext i
  rw [rank,rank,leq]

lemma enlarged_min (hs : proper s D) (b : R[X])
    (hm : ∀ p ∈ s, b.natDegree ≤ p.natDegree) :
    ∀ p ∈ enlarge s T, b.natDegree ≤ p.natDegree := by
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · exact hm _ hp
  obtain ⟨⟨q,t⟩,hq,rfl⟩ := mem_image.mp hp
  have hq' := (mem_product.mp hq).1
  rw [shift_deg _ (hs _ hq').2.1]
  exact hm _ hq'

def Win (s : Finset R[X]) (C : Type) :=
  ∃ (B : Finset R) (T : Finset ℕ), ∀ χ : R → C,
    ∃ x ∈ B, ∃ n ∈ T, 0 < n ∧ ∀ p ∈ s, χ (x + p.eval (n:R)) = χ x

def Sees (s : Finset R[X]) (T : Finset ℕ) {C : Type} (χ : R → C) (x : R) (a : C) :=
  ∃ n ∈ T, 0 < n ∧ ∀ p ∈ s, χ (x + p.eval (n:R)) = a

def Focus (s : Finset R[X]) (C : Type) (r : ℕ) :=
  ∃ (B : Finset R) (T : Finset ℕ), ∀ χ : R → C, ∃ x ∈ B,
    Sees s T χ x (χ x) ∨ ∃ F : Finset C, r ≤ F.card ∧ ∀ a ∈ F, Sees s T χ x a

lemma focus_zero (s : Finset R[X]) (C : Type) : Focus s C 0 := by
  exact ⟨{0},∅,fun χ => ⟨0,mem_singleton_self _,Or.inr
    ⟨∅,Nat.zero_le _,fun _ h => (notMem_empty _ h).elim⟩⟩⟩


/-- Make a whole finite window of colors recur simultaneously. -/
lemma windows {b : R[X]} (B : Finset R) (C : Type)
    (h : Win (reduced (enlarge s T) b 0) (↥B → C)) :
    ∃ (U : Finset R) (V : Finset ℕ), ∀ χ : R → C, ∃ u ∈ U, ∃ n ∈ V, 0 < n ∧
      ∀ z ∈ B, ∀ p ∈ enlarge s T,
      χ (u + (p.eval (n:R) - b.eval (n:R)) + z) = χ (u + z) := by
  obtain ⟨U,V,h⟩ := h
  refine ⟨U,V,?_⟩
  intro χ
  obtain ⟨u,hu,n,hn,hpos,he⟩ := h (fun u z => χ (u+z.val))
  refine ⟨u,hu,n,hn,hpos,?_⟩
  intro z hz p hp
  by_cases heq : p = b
  · simp [heq]
  have hp' : p-b ∈ reduced (enlarge s T) b 0 := mem_image.mpr
    ⟨p,mem_erase.mpr ⟨heq,mem_union_left _ hp⟩,rfl⟩
  simpa [eval_sub] using congrFun (he (p-b) hp') ⟨z,hz⟩

def points (s : Finset R[X]) (B : Finset R) (T : Finset ℕ) : Finset R :=
  B ∪ (B ×ˢ s ×ˢ T).image fun a => a.1 + a.2.1.eval (a.2.2 : R)


lemma focus_succ {b : R[X]} {C : Type} {r : ℕ}
    (h : ∀ V : Finset ℕ, ∀ F : Type, [Fintype F] → Win (reduced (enlarge s V) b 0) F)
    (hr : Focus s C r) [Fintype C] : Focus s C (r+1) := by
  obtain ⟨B,V,hB⟩ := hr
  obtain ⟨U,W,hU⟩ := windows V (points s B V) C (h V _)
  let B₀ := (U ×ˢ B).image fun a => a.1 + a.2
  let B₁ := (B₀ ×ˢ W).image fun a => a.1 - b.eval (a.2:R)
  let T' := V ∪ W ∪ (W ×ˢ V).image fun a => a.1 + a.2
  refine ⟨B₀ ∪ B₁,T',?_⟩
  intro χ
  obtain ⟨u,hu,n,hn,hpos,hwin⟩ := hU χ
  obtain ⟨x,hx,hh⟩ := hB fun z => χ (u+z)
  have hx₀ : u + x ∈ B₀ := mem_image.mpr ⟨(u,x),mem_product.mpr ⟨hu,hx⟩,rfl⟩
  by_cases win : Sees s V (fun z => χ (u+z)) x (χ (u+x))
  · obtain ⟨t,ht,ht',htc⟩ := win
    refine ⟨u+x,mem_union_left _ hx₀,Or.inl ⟨t,mem_union_left _ (mem_union_left _ ht),
      ht',fun p hp => ?_⟩⟩
    rw [add_assoc]
    exact htc p hp
  obtain ⟨F,hF,hc⟩ := hh.resolve_left win
  have hne : χ (u+x) ∉ F := fun ha => win (hc _ ha)
  let y := u + x - b.eval (n:R)
  have hy : y ∈ B₁ := mem_image.mpr ⟨(u+x,n),mem_product.mpr ⟨hx₀,hn⟩,rfl⟩
  refine ⟨y,mem_union_right _ hy,Or.inr ⟨insert (χ (u+x)) F,?_,?_⟩⟩
  · rw [card_insert_of_notMem hne]
    exact Nat.succ_le_succ hF

  intro a ha
  rcases mem_insert.mp ha with rfl|ha
  · refine ⟨n,mem_union_left _ (mem_union_right _ hn),hpos,?_⟩
    intro p hp
    convert hwin x (mem_union_left _ hx) p (mem_union_left _ hp) using 2
    dsimp [y]
    abel
  obtain ⟨t,ht,ht',htc⟩ := hc _ ha
  refine ⟨n+t,mem_union_right _ (mem_image.mpr ⟨(n,t),mem_product.mpr ⟨hn,ht⟩,rfl⟩),
    by omega,?_⟩
  intro p hp
  have hz : x + p.eval (t:R) ∈ points s B V :=
    mem_union_right _ (mem_image.mpr ⟨(x,p,t),mem_product.mpr
      ⟨hx,mem_product.mpr ⟨hp,ht⟩⟩,rfl⟩)
  have hq : Mix.shift (t:R) p ∈ enlarge s V :=
    mem_union_right _ (mem_image.mpr ⟨(p,t),mem_product.mpr ⟨hp,ht⟩,rfl⟩)
  apply Eq.trans _ (htc p hp)
  apply Eq.trans _ (hwin _ hz _ hq)
  congr 1
  rw [shift_eval,Nat.cast_add]
  dsimp [y]
  abel


lemma finish {C : Type} [Fintype C] (h : Focus s C (Fintype.card C+1)) : Win s C := by
  obtain ⟨B,U,h⟩ := h
  refine ⟨B,U,?_⟩
  intro χ
  obtain ⟨x,hx,hx'⟩ := h χ
  refine ⟨x,hx,hx'.resolve_right ?_⟩
  rintro ⟨F,hF,_⟩
  exact (Nat.not_succ_le_self _) (hF.trans (card_le_univ _))

lemma inductive_win (D : ℕ) (s : Finset R[X]) (hs : proper s D) :
    ∀ C : Type, [Fintype C] → Win s C := by
  have wf : WellFounded (fun (u v : Finset R[X]) => PET.WeightLT D (rank u D) (rank v D)) :=
    (PET.weightLT_wellFounded D).onFun
  induction s using wf.induction with
  | h s ih =>
    intro C hC
    by_cases hn : s.Nonempty
    · obtain ⟨b,hb,hm⟩ := exists_min_image s natDegree hn
      have aux (U : Finset ℕ) : ∀ F : Type, [Fintype F] → Win (reduced (enlarge s U) b 0) F := by
        have hb' : b ∈ enlarge s U := mem_union_left _ hb
        have he := enlarged U hs
        have hl := descend _ he 0 hb' (enlarged_min U hs b hm)
        rw [same_rank U hs] at hl
        exact ih _ hl (reduced_proper _ he hb' 0)
      have all (r : ℕ) : Focus s C r := by
        induction r with
        | zero => exact focus_zero s C
        | succ r hr => exact focus_succ aux hr
      exact finish (all _)
    exact ⟨{0},{1},fun χ => ⟨0,mem_singleton_self _,1,mem_singleton_self _,one_pos,
      fun p hp => (hn ⟨p,hp⟩).elim⟩⟩


/-- Finite polynomial van der Waerden with a common finite set of witnesses
for every coloring. The ranges are independent of fiber and dilation. -/
theorem vdW (s : Finset R[X]) (hs : ∀ p ∈ s, p.eval 0 = 0) (C : Type) [Fintype C] :
    Win s C := by
  have he : proper (s.erase 0) (s.sup natDegree) := by
    intro p hp
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    have hz : p.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero,hs p hp]
    refine ⟨hz,?_,le_sup hp⟩
    by_contra! hh
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hh)
    rw [hz,map_zero] at e
    exact hne e
  obtain ⟨B,U,h⟩ := inductive_win _ _ he C
  refine ⟨B,U,?_⟩
  intro χ
  obtain ⟨x,hx,n,hn,hpos,hw⟩ := h χ
  refine ⟨x,hx,n,hn,hpos,?_⟩
  intro p hp
  by_cases hz : p = 0
  · simp [hz]
  exact hw p (mem_erase.mpr ⟨hz,hp⟩)

end Progressions.PSZ.Color

