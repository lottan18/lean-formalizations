import Progressions.TwinProof

/-! Sections 1 and 7 of Lott–Ponagandla, arXiv:2505.17375v2.

The family of shifts is selected before the polynomials. Corollary 1.1
applies to every choice with the relative upper density in (1.2).
In §7 we apply transference to Q_j(y) = P_j(Wy)/W. Its estimates are
uniform in W, as the polynomials vary with the cutoff. The two averaging
lengths come from the endpoint correction in the prime lattice proof. -/

open Finset Filter
noncomputable section
namespace Progressions.Twins

variable {H S : Finset ℕ} {m : ℕ} {ε ε' : ℝ}

def Relative (H : Finset ℕ) (m : ℕ) (ε : ℝ) (S : Finset ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop,
    δ * ((ambient H m ε N).card : ℝ) ≤ (selected H m ε S N).card

theorem Count.lower_exponent (hc : Count H m ε) (hl : ε' ≤ ε) : Count H m ε' := by
  classical
  obtain ⟨c,hc,hn⟩ := hc
  refine ⟨c,hc,?_⟩
  filter_upwards [hn] with N hn
  apply hn.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hi,hr,hh⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hi,fun p hp hd => ?_,hh⟩
  exact (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (mem_Icc.mp hi).1 : (1:ℝ) ≤ n) hl).trans_lt (hr p hp hd)

theorem Relative.primes (hd : DenseConclusion H m ε) (hr : Relative H m ε S) :
    ShiftConclusion S := by
  obtain ⟨δ,hδ,h⟩ := hr
  intro k P hp
  obtain ⟨N,hN,ht⟩ := (h.and_eventually (hd k P hp δ hδ)).exists
  obtain ⟨x,y,hx,hy,hw⟩ := ht _ (filter_subset _ _) hN
  refine ⟨x,y,hx,hy,fun a ha j => ?_⟩
  obtain ⟨z,hz,hz'⟩ := hw j
  refine ⟨z+a,(mem_filter.mp hz).2 a ha,?_⟩
  rw [Nat.cast_add,hz']
  ring

/-- The set of translates, the lower bound and the conclusions for the
same exponent. This records (1.1), Theorem 1, and both the selection
in (1.2) and its implication for the fixed shifts in Corollary 1.1. -/
def Conclusions (H : Finset ℕ) (m : ℕ) (ε : ℝ) : Prop :=
  Count H m ε ∧ DenseConclusion H m ε ∧
    (∃ S ⊆ H, S.card = m+1 ∧ Relative H m ε S) ∧
    ∀ S ⊆ H, S.card = m+1 → Relative H m ε S → ShiftConclusion S

theorem conclusions (ha : Admissible H) (he : 0 < ε) (hc : Count H m ε) :
    Conclusions H m ε := by
  have hd := polynomial_progressions _ _ _ ha he hc
  obtain ⟨S,hS,hR⟩ := fixed_shifts hc
  obtain ⟨hs,hc'⟩ := mem_powersetCard.mp hS
  exact ⟨hc,hd,⟨S,hs,hc',hR⟩,fun _ _ _ hr => Relative.primes hd hr⟩

end Progressions.Twins
