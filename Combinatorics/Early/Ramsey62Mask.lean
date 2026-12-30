import Early.Ramsey62Bits

/-! The first local sieve. Each position in the overlap must have two
color degrees in {0,2,5}, from intersections of pentagons. -/

open Finset
namespace Early.Ramsey.FKR

def positions : List P := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

lemma positions_nodup : positions.Nodup := by decide
@[simp] lemma all_positions (p : P) : p ∈ positions := by revert p; decide
@[simp] lemma positions_set : positions.toFinset = univ := by ext; simp

def line (t : Bool) (p : P) (j : D) : List P :=
  positions.filter fun q => decide (p ≠ q ∧ table t p q = j)

lemma line_nodup (t : Bool) (p : P) (j : D) : (line t p j).Nodup :=
  positions_nodup.filter _

@[simp] lemma mem_line {t : Bool} {p q : P} {j : D} :
    q ∈ line t p j ↔ p ≠ q ∧ table t p q = j := by simp [line]

set_option maxHeartbeats 1000000 in
lemma line_length (t : Bool) (p : P) (j : D) : (line t p j).length = 5 := by
  revert t p j
  decide +kernel

lemma line_card (t : Bool) (p : P) (j : D) : (line t p j).toFinset.card = 5 := by
  rw [List.toFinset_card_of_nodup (line_nodup _ _ _),line_length]

def Valid (n : ℕ) := n = 0 ∨ n = 2 ∨ n = 5

def Two (f : D → Prop) : Prop :=
  (f 0 ∧ f 1) ∨ (f 0 ∧ f 2) ∨ (f 1 ∧ f 2)

def Eligible (t : Bool) (s : Finset P) : Prop :=
  3 ≤ s.card ∧ s.card ≤ 14 ∧
    ∀ p ∈ s, Two (fun j => Valid (s ∩ (line t p j).toFinset).card)

namespace Bits

def degreeOK (l : List P) :=
  neg (countAtLeast bit l 1) |||
    (countAtLeast bit l 2 &&& neg (countAtLeast bit l 3)) ||| countAtLeast bit l 5

def twoOK (f : D → ℕ) := (f 0 &&& f 1) ||| (f 0 &&& f 2) ||| (f 1 &&& f 2)

def good (t : Bool) :=
  countAtLeast bit positions 3 &&& countAtLeast (fun j => neg (bit j)) positions 2 &&&
    meet (fun p => neg (bit p) ||| twoOK (fun j => degreeOK (line t p j))) positions

lemma degreeOK_spec (s : Finset P) (t : Bool) (p : P) (j : D) :
    (degreeOK (line t p j)).testBit (pack s.toList) = true ↔
    Valid (s ∩ (line t p j).toFinset).card := by
  have h := line_nodup t p j
  have ht : (s ∩ (line t p j).toFinset).card ≤ 5 := by
    rw [← line_card t p j]
    exact card_le_card inter_subset_right
  simp only [degreeOK,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
    neg_spec (pack_lt _), Bool.not_eq_true',← Bool.not_eq_true,atLeast_set _ h, Valid]
  omega

lemma good_spec (s : Finset P) (t : Bool) :
    (good t).testBit (pack s.toList) = true ↔ Eligible t s := by
  simp only [good,Nat.testBit_and,Bool.and_eq_true,atLeast_set _ positions_nodup,
    atLeast_compl _ positions_nodup,positions_set,inter_univ,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,meet_spec _ _ (pack_lt _),Nat.testBit_or,Bool.or_eq_true,
    neg_spec (pack_lt _),bit_spec _ _ (pack_lt _),Bool.not_eq_true',← Bool.not_eq_true,
    pack_mem,mem_toList,all_positions,forall_true_left,twoOK,degreeOK_spec,Eligible,Two]
  rw [show (2 ≤ 16 - s.card) ↔ (s.card ≤ 14) by omega]
  simp only [or_assoc]
  simp only [or_iff_not_imp_left,not_not,and_assoc]

end Bits
end Early.Ramsey.FKR
