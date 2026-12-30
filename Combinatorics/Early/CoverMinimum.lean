import Early.CoverPeriods
import Early.CoverExclude
import Early.CoverExamples

/-! Propositions 2.5 and 1.2. For Proposition 2.5 the same period and
partition checks as in §3 combine the short case split of §2. The larger
search only has to rule out systems with minimum modulus at least 3.
Minimal subsystems then suffice for the statement about all covers. -/
open Finset
namespace Early.Cover

variable {S : System} {k : ℕ}

theorem proposition_2_5 (hk : k ≤ 4) : ¬ Member k S := by
  rintro ⟨hv,hd,hs,hc,hm⟩
  obtain ⟨M,hM,hu⟩ := periods hv hc hm (hs.le.trans hk) (by decide) check_periods4
  obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp four_certified M hM)
  obtain ⟨_,he⟩ := certificate ht (of_decide_eq_true hp) hv hc (fun c h => (hv c h).1)
    hu hd (hs.le.trans hk)
  obtain ⟨c,hc,_⟩ := hc 0
  exact List.not_mem_nil (he c hc)

theorem five_lower (hv : Valid S) (hd : Distinct S) (hc : Covers S) : 5 ≤ S.card := by
  obtain ⟨T,ht,hc,hm⟩ := minimal_subsystem hc
  have hT : Member T.card T := ⟨hv.mono ht,hd.mono ht,rfl,hc,hm⟩
  exact le_trans (Nat.lt_of_not_ge (fun h => proposition_2_5 h hT)) (card_le_card ht)

theorem five_member : Member 5 five := by
  obtain ⟨hv,hd,hs,_,hc⟩ := equation_2
  refine ⟨hv,hd,hs,hc,fun c h he => ?_⟩
  have hu := five_lower (hv.mono (erase_subset c _)) (hd.mono (erase_subset c _)) he
  exact (card_erase_lt_of_mem h).not_ge (hs.le.trans hu)

theorem eleven_minimal (hv : Valid S) (hd : Distinct S) (hc : Covers S)
    (hm : Irredundant S) (hl : high S 3) (hk : S.card ≤ 11) :
    S.card = 11 ∧ ∀ c ∈ S, c.2 ∈ eleven := by
  obtain ⟨M,hM,hu⟩ := periods hv hc hm hk le_rfl check_periods11
  have he : M ∈ directPeriods ∨ M=84 ∨ M=180 ∨ M=240 := by
    simp only [periods11,directPeriods,List.mem_cons,List.not_mem_nil,or_false] at hM ⊢
    tauto
  rcases he with he|rfl|rfl|rfl
  · exact direct_result he hv hc hl hu hd hk
  · exact (exclude84 hv hc hl hu hd hk).elim
  · exact (exclude5 (U := 36) (by decide) hv hc hl hu hd hk).elim
  · exact (exclude5 (U := 48) (by decide) hv hc hl hu hd hk).elim

theorem eleven_only (hv : Valid S) (hd : Distinct S) (hc : Covers S)
    (hl : high S 3) (hk : S.card ≤ 11) :
    S.card = 11 ∧ Irredundant S ∧ S.image Prod.snd = eleven.toFinset := by
  obtain ⟨T,ht,hc,hm⟩ := minimal_subsystem hc
  obtain ⟨hT,hu⟩ := eleven_minimal (hv.mono ht) (hd.mono ht) hc hm
    (fun c h => hl c (ht h)) ((card_le_card ht).trans hk)
  have he : T = S := eq_of_subset_of_card_le ht (by omega)
  subst T
  refine ⟨hT,hm,eq_of_subset_of_card_le ?_ ?_⟩
  · intro m h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact List.mem_toFinset.mpr (hu c hc)
  · rw [card_image_of_injOn hd,hT]
    decide +kernel

theorem eleven_lower (hv : Valid S) (hd : Distinct S) (hc : Covers S) (hl : high S 3) :
    11 ≤ S.card := by
  rcases le_total 11 S.card with h|h
  · exact h
  · exact (eleven_only hv hd hc hl h).1.ge

theorem proposition_1_2 :
    IsLeast {k : ℕ | ∃ S : System, Valid S ∧ Distinct S ∧ S.card = k ∧
      high S 3 ∧ CoversInt S} 11 := by
  constructor
  · obtain ⟨hv,hd,hs,hl,hc⟩ := equation_3
    exact ⟨krukenberg,hv,hd,hs,hl,hv.covers_iff.mp hc⟩
  · rintro k ⟨S,hv,hd,rfl,hl,hc⟩
    exact eleven_lower hv hd (hv.covers_iff.mpr hc) hl

theorem min_two (hv : Valid S) (hd : Distinct S) (hc : Covers S)
    (hk : S.card ≤ 10) : ∃ c ∈ S, c.2 = 2 := by
  by_contra! h
  have hl : high S 3 := fun c ht => by have := h c ht; have := hv c ht; omega
  have := eleven_lower hv hd hc hl
  omega

end Early.Cover
