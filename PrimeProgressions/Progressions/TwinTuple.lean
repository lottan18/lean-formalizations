import Progressions.PrimeLattice

/-! The normalized Engelsma tuple used for the gap 246. The numerical
data agree with Axiom Math's PrimeGapsLib, Gap246/Tuple/H50.lean.
The residue witnesses below are checked directly by Lean's kernel. -/
open Finset
namespace Progressions.Twins

def engelsma50 : Finset ℕ :=
  [0, 4, 6, 16, 30, 34, 36, 46, 48, 58, 60, 64, 70, 78, 84, 88, 90, 94, 100, 106,
   108, 114, 118, 126, 130, 136, 144, 148, 150, 156, 160, 168, 174, 178, 184, 190,
   196, 198, 204, 210, 214, 216, 220, 226, 228, 234, 238, 240, 244, 246].toFinset

theorem engelsma50_card : engelsma50.card = 50 := by decide +kernel

theorem engelsma50_nonempty : engelsma50.Nonempty :=
  Finset.card_pos.mp (by rw [engelsma50_card]; decide)

theorem engelsma50_min : engelsma50.min' engelsma50_nonempty = 0 := by
  rw [min'_eq_iff]
  exact ⟨by decide +kernel,fun _ _ => Nat.zero_le _⟩

theorem engelsma50_max : engelsma50.max' engelsma50_nonempty = 246 := by
  rw [max'_eq_iff]
  decide +kernel

theorem engelsma50_diameter :
    engelsma50.max' engelsma50_nonempty - engelsma50.min' engelsma50_nonempty = 246 := by
  rw [engelsma50_max,engelsma50_min,Nat.sub_zero]

/-- One omitted residue for each prime at most 50. -/
private def omitted : ℕ → ℕ
  | 3 | 5 => 2
  | 7 | 23 => 5
  | 11 => 10
  | 13 => 11
  | 19 | 29 | 43 => 9
  | 31 => 14
  | 47 => 18
  | _ => 1

private theorem omitted_spec : ∀ p ∈ range 51, Nat.Prime p →
    ∀ h ∈ engelsma50, omitted p % p ≠ h % p := by
  decide +kernel

theorem engelsma50_admissible : Admissible engelsma50 := by
  intro p hp
  rcases lt_or_ge p 51 with h|h
  · exact ⟨omitted p,omitted_spec p (mem_range.mpr h) hp⟩
  have hc : (engelsma50.image (fun a => a % p)).card < (range p).card := by
    rw [card_range]
    exact card_image_le.trans_lt (by rw [engelsma50_card]; omega)
  obtain ⟨a,ha,hmiss⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨a,fun b hb he => hmiss (mem_image.mpr ⟨b,hb,?_⟩)⟩
  exact he.symm.trans (Nat.mod_eq_of_lt (mem_range.mp ha))

theorem engelsma50_polymath {ε : ℝ} (he : 0 < ε) (hc : Count engelsma50 1 ε) :
    PolymathInput := by
  refine ⟨engelsma50,engelsma50_card,engelsma50_admissible,?_,ε,he,hc⟩
  intro a _ b hb
  have ht := le_max' engelsma50 b hb
  rw [engelsma50_max] at ht
  exact ht.trans (Nat.le_add_left _ _)

/-- The remaining number-theoretic input for this specific tuple is
the quantitative count of rough translates containing two primes. -/
theorem gap_of_engelsma50 (ht : twinTheorem) {ε : ℝ} (he : 0 < ε)
    (hc : Count engelsma50 1 ε) : GapConclusion :=
  corollary_1_2 (engelsma50_polymath he hc) ht

end Progressions.Twins
