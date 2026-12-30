import Early.SumProductEight

/-! Completing the order argument for Lemma 3.9. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y R : K} {m n : ℕ} {A : Finset K}

theorem Rapid.eight (h : Rapid A) (hk : A.card=8) : 22 ≤ (A+A).card := by
  let v := A.orderEmbOfFin hk
  have hm (i : Fin 8) : v i ∈ A := A.orderEmbOfFin_mem hk i
  have ht (i j : Fin 8) (hij : i<j) : v i < v j := v.strictMono hij
  have hd (i j k : Fin 8) (hij : i<j) (hjk : j<k) : 2*v i ≤ v k :=
    h.2 _ (hm i) _ (hm j) _ (hm k) (ht _ _ hij) (ht _ _ hjk)
  have hs : Spaced (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) :=
    ⟨h.1 _ (hm 0),ht _ _ (by decide),ht _ _ (by decide),ht _ _ (by decide),
      ht _ _ (by decide),ht _ _ (by decide),ht _ _ (by decide),ht _ _ (by decide),
      hd _ 2 _ (by decide) (by decide),hd _ 3 _ (by decide) (by decide),
      hd _ 4 _ (by decide) (by decide),hd _ 5 _ (by decide) (by decide),
      hd _ 6 _ (by decide) (by decide)⟩
  let S := terms (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
  have hu : S.toFinset ⊆ A+A := by
    intro z hz
    simp only [List.mem_toFinset,S,terms,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact add_mem_add (hm _) (hm _)
  by_contra hn
  have hl : S.toFinset.card = 21 := hs.length
  have he := eq_of_subset_of_card_le hu (by omega)
  have hall (i j : Fin 8) : v i+v j ∈ S := by
    rw [←List.mem_toFinset,he]
    exact add_mem_add (hm _) (hm _)
  obtain ⟨hc,hd'⟩ := hs.first (hall 2 0) (hall 2 1)
  obtain ⟨he',hf⟩ := hs.middle hc hd' (hall 4 0) (hall 4 1) (hall 4 2)
  have hg := hs.seventh hc hd' he' hf (hall 6 0) (hall 6 1)
  exact hs.last hc hf hg (hall 6 1) (hall 6 2) (hall 6 6)

theorem lemma_3_9 (hx : 0 < x) (hy : 0 < y) (hr : 2 ≤ R)
    (he : (geometric x R m ∪ geometric y R n).card = 8) :
    let A := geometric x R m ∪ geometric y R n
    22 ≤ (A+A).card := (rapid_union hx hy hr m n).eight he

end Early.SumProduct
