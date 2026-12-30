import Early.CoverPowers

/-! Jenkin–Simpson's size bound, Proposition 3.1. Hall's marriage
theorem gives a short proof of the cited bound: if there are at least
as many exclusions as classes, some nonempty family of coordinates
can simultaneously eliminate every class depending on that family. -/
open Finset
namespace Early.Cover

def neighbors (S : System) (D : Finset Slot) :=
  S.filter (fun c => ∃ u ∈ D, value u ∣ c.2)

variable {S : System} {P : Finset Slot}

private theorem hall (h : P.Nonempty) (hcard : S.card ≤ P.card) :
    ∃ D ⊆ P, D.Nonempty ∧ ∃ f : (neighbors S D) → Slot, Function.Injective f ∧
      ∀ c, f c ∈ D ∧ value (f c) ∣ c.val.2 := by
  classical
  let F := P.powerset.filter Finset.Nonempty
  let δ := fun D => (D.card:ℤ) - (neighbors S D).card
  have hp : P ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨D,hd,hmax⟩ := exists_max_image F δ ⟨P,hp⟩
  obtain ⟨hd,hn⟩ := mem_filter.mp hd
  let I := neighbors S D
  let N := fun c : I => D.filter (fun u => value u ∣ c.val.2)
  have hm (A : Finset Slot) (ha : A ⊆ D) :
      (A.card:ℤ) - (neighbors S A).card ≤ (D.card:ℤ)-I.card := by
    rcases A.eq_empty_or_nonempty with he|hne
    · have hu : 0 ≤ δ P := by
        have hc : (neighbors S P).card ≤ S.card := card_filter_le _ _
        unfold δ
        omega
      refine le_trans ?_ (hu.trans (hmax _ hp))
      rw [he,card_empty]
      omega
    exact hmax A (mem_filter.mpr ⟨mem_powerset.mpr (ha.trans (mem_powerset.mp hd)),hne⟩)
  suffices ∀ T : Finset I, T.card ≤ (T.biUnion N).card by
    obtain ⟨f,hf,hf'⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp this
    exact ⟨D,mem_powerset.mp hd,hn,f,hf,fun c => mem_filter.mp (hf' c)⟩
  intro T
  let A := D \ T.biUnion N
  let V := T.image Subtype.val
  have hv : V ⊆ I := by
    intro c hc
    obtain ⟨c,_,rfl⟩ := mem_image.mp hc
    exact c.property
  have hV : V.card = T.card := card_image_of_injective _ Subtype.val_injective
  have hA : neighbors S A ⊆ I \ V := by
    intro c hc
    obtain ⟨hs,u,hu,hc⟩ := mem_filter.mp hc
    obtain ⟨hu,he⟩ := mem_sdiff.mp hu
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,u,hu,hc⟩,?_⟩
    intro hv'
    obtain ⟨c,ht,rfl⟩ := mem_image.mp hv'
    exact he (mem_biUnion.mpr ⟨c,ht,mem_filter.mpr ⟨hu,hc⟩⟩)
  have ht : T.biUnion N ⊆ D := by
    intro u hu
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp hu
    exact (mem_filter.mp hc).1
  have h₁ : A.card = D.card-(T.biUnion N).card := card_sdiff_of_subset ht
  have h₂ := card_le_card hA
  rw [card_sdiff_of_subset hv] at h₂
  have h₃ := hm A sdiff_subset
  have h₄ := card_le_card hv
  omega

theorem proposition_3_1 (h : Valid S) (hc : Covers S) (hm : Irredundant S) :
    (∑ p ∈ (period S).primeFactors, (period S).factorization p * (p-1)) + 1 ≤ S.card := by
  rw [←slots_card]
  by_contra! hsmall
  have hle : S.card ≤ (slots (period S)).card := by omega
  obtain ⟨c,hc',_⟩ := hc 0
  have hn := card_pos.mp ((card_pos.mpr (show S.Nonempty from ⟨c,hc'⟩)).trans_le hle)
  obtain ⟨D,hd,hne,f,hf,hv⟩ := hall hn hle
  let I := neighbors S D
  have hI : I.Nonempty := by
    obtain ⟨u,hu⟩ := hne
    have hp := slot_spec (hd hu)
    by_contra he
    apply avoids_lcm_set (j := u.2.1) (g := (Prod.snd : Class → ℕ)) hp.1.1 _ hp.2
    intro c hcs hdiv
    exact he ⟨c,mem_filter.mpr ⟨hcs,u,hu,hdiv⟩⟩
  let U := period (S \ I)
  have hu : ∀ i : I, ¬ value (f i) ∣ U := by
    intro i
    have hp := (slot_spec (hd (hv i).1)).1.1
    refine avoids_lcm_set hp fun c hc => ?_
    obtain ⟨hs,hi⟩ := mem_sdiff.mp hc
    exact fun hdiv => hi (mem_filter.mpr ⟨hs,f i,(hv i).1,hdiv⟩)
  have hg : Covers (S \ I) := by
    intro x
    obtain ⟨y,hy,hy'⟩ := avoid_matched (univ : Finset I) f (fun i => i.val.1)
      hf (fun i _ => (slot_spec (hd (hv i).1)).1) (fun i _ => hu i) x
    obtain ⟨c,hcs,hyc⟩ := hc y
    have he : c ∉ I := by
      intro hi
      have hmod : y ≡ c.1 [MOD c.2] := Eq.trans hyc (Nat.mod_eq_of_lt (h c hcs).2).symm
      exact hy' ⟨c,hi⟩ (mem_univ _) (hmod.of_dvd (hv ⟨c,hi⟩).2)
    exact Covered.periodic ⟨c,mem_sdiff.mpr ⟨hcs,he⟩,hyc⟩ hy.symm
  obtain ⟨i,hi⟩ := hI
  apply hm i (mem_filter.mp hi).1
  intro x
  apply (hg x).mono
  intro c hc
  obtain ⟨hs,he⟩ := mem_sdiff.mp hc
  exact mem_erase.mpr ⟨fun eq => he (eq.symm ▸ hi),hs⟩

end Early.Cover
