import Early.CoverClip
import Early.CoverCert432
import Early.CoverCertExtra

/-! Remaining periods 84, 180 and 240. For p=5 the cases with
fewer than nine p-multiples have at least two singleton parts. We
combine those restrictions before applying the binary partition test. -/
open Finset
namespace Early.Cover

variable {U : ℕ} {S : System}

theorem exclude84 (hv : Valid S) (hc : Covers S) (hl : high S 3)
    (hd : divides S 84) (hs : Distinct S) (hb : S.card ≤ 11) : False := by
  have hp : Nat.Prime 7 := by decide
  have hd' : divides S (7*12) := hd
  have hn : ¬ Covers (base 7 S) := fun h => base_result (M := 12) (by decide)
    (hv.mono (base_subset _ _)) h (fun c hc => hl _ (base_subset _ _ hc))
    (base_divides hp hd') (hs.mono (base_subset _ _)) ((card_le_card (base_subset _ _)).trans hb)
  have hh := (prime_fill hp (by decide : Nat.Coprime 12 7) hv hc hd').lower hn
  exact (show (divisors 12).card < 7 by decide +kernel).not_ge
    (hh.trans (top_card hp.pos (by decide) hd' hs))

theorem exclude5 (hU : U ∈ [36,48]) (hv : Valid S) (hc : Covers S) (hl : high S 3)
    (hd : divides S (5*U)) (hs : Distinct S) (hb : S.card ≤ 11) : False := by
  have hu : 0 < U := by simp at hU; omega
  have hp : Nat.Prime 5 := by decide
  have hcop : Nat.Coprime U 5 := by simp at hU; rcases hU with rfl|rfl <;> decide
  have hm := prime_fill hp hcop hv hc hd
  have hB := base_subset 5 S
  have hlow : high (base 5 S) 3 := fun c hc => hl _ (hB hc)
  have hdiv := base_divides hp hd
  have hcard := split_card 5 S
  have hn : ¬ Covers (base 5 S) := fun h => base_result
    (M := U) (by simp at hU ⊢; omega) (hv.mono hB) h hlow hdiv (hs.mono hB) (by omega)
  have htop := hm.lower hn
  by_cases hfew : (base 5 S).card ≤ 2
  · have hh := capacity hp hu hv hc hd hs hl hfew (W := U-U/3-U/4) (by omega)
    simp at hU
    rcases hU with rfl|rfl
    · exact (show (∑ d ∈ divisors 36, min 15 (36/d)) < 5*15 by decide +kernel).not_ge hh
    · exact (show (∑ d ∈ divisors 48, min 20 (48/d)) < 5*20 by decide +kernel).not_ge hh
  obtain ⟨v,hv',ht,r,hr,hc'⟩ := single_reduction hp.pos hu hd hs hm hn
  have h₂ : 2 ≤ v := by
    have hp' := Nat.pos_of_dvd_of_pos hv' hu
    by_contra! h
    have he : v=1 := by omega
    rw [he, show (divisors 1).card = 1 by decide] at ht
    omega
  exact extra_result hU (hv.mono hB) hc' hlow hdiv (hs.mono hB)
    (by change _ ≤ extraBound v; unfold extraBound; omega) hv' h₂ hr

end Early.Cover
