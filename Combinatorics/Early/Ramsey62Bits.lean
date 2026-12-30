import Early.Ramsey62Basic
import Mathlib.Data.List.FinRange

/-! Simultaneous evaluation of finite subsets of the sixteen positions.
Bit n stands for the subset whose characteristic function is the binary
expansion of n. All truth tables below are evaluated by the Lean kernel. -/

open Finset
namespace Early.Ramsey.FKR.Bits

def column (k : ℕ) : ℕ → ℕ
  | 0 => (2^(2^k) - 1) <<< (2^k)
  | n+1 => (column k n) ||| (column k n <<< 2^(k+1+n))

lemma column_spec (k n j : ℕ) :
    (column k n).testBit j = true ↔ j < 2^(k+1+n) ∧ j.testBit k = true := by
  induction n generalizing j with
  | zero =>
    simp only [column,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_two_pow_sub_one,Nat.add_zero]
    have he : 2^(k+1) = 2^k * 2 := pow_succ _ _
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨by omega,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h₁ (by omega)⟩
    · rintro ⟨h₁,h₂⟩
      have := Nat.ge_two_pow_of_testBit h₂
      omega
  | succ n ih =>
    simp only [column,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,ih]
    rw [← Nat.add_assoc,pow_succ]
    by_cases h : 2^(k+1+n) ≤ j
    · have eq : (j-2^(k+1+n)).testBit k = j.testBit k := by
        rw [← Nat.testBit_two_pow_add_gt (show k < k+1+n by omega) (j-2^(k+1+n)),
          Nat.add_sub_of_le h]
      rw [eq]
      cases j.testBit k <;> simp only [Bool.false_eq_true, and_false, or_false, and_true]
      omega
    rw [and_iff_right (show j < _ from Nat.lt_of_not_ge h), and_iff_right (show j < 2^(k+1+n)*2 by omega)]
    simp [show ¬j ≥ 2^(k+1+n) from h]

def width := 2^16
def yes := (1 <<< width : ℕ) - 1
def neg (n : ℕ) := yes ^^^ n
def bit (i : P) := column i.val (15-i.val)

lemma bit_spec (i : P) (n : ℕ) (h : n < width) :
    (bit i).testBit n = n.testBit i.val := by
  have he : i.val+1+(15-i.val) = 16 := by omega
  exact Bool.eq_iff_iff.mpr (by rw [bit,column_spec,he]; exact and_iff_right h)

lemma yes_spec {n : ℕ} (h : n < width) : yes.testBit n = true := by
  simp [yes,Nat.shiftLeft_eq,h]

lemma neg_spec {n : ℕ} (h : n < width) (v : ℕ) :
    (neg v).testBit n = !(v.testBit n) := by
  simp [neg,yes_spec h]

def join {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: l => f a ||| join f l

def meet {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => yes
  | a :: l => f a &&& meet f l

lemma join_spec {α : Type} (f : α → ℕ) (l : List α) (n : ℕ) :
    (join f l).testBit n = true ↔ ∃ a ∈ l, (f a).testBit n = true := by
  induction l <;> simp [join, *]

lemma meet_spec {α : Type} (f : α → ℕ) (l : List α) {n : ℕ} (h : n < width) :
    (meet f l).testBit n = true ↔ ∀ a ∈ l, (f a).testBit n = true := by
  induction l <;> simp [meet,yes_spec h, *]

def pack (l : List P) := join (fun j : P => 2^j.val) l

lemma pack_spec (l : List P) (n : ℕ) :
    (pack l).testBit n = true ↔ ∃ i ∈ l, i.val = n := by
  simp [pack,join_spec,Nat.testBit_two_pow]

lemma pack_mem (l : List P) (i : P) : (pack l).testBit i.val = true ↔ i ∈ l := by
  simp [pack_spec,Fin.val_inj]

lemma pack_lt (l : List P) : pack l < width := by
  by_contra! h
  obtain ⟨j,hj,he⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (n:=16) h
  obtain ⟨i,_,hi⟩ := (pack_spec l j).mp he
  omega

def countAtLeast (f : P → ℕ) : List P → ℕ → ℕ
  | _, 0 => yes
  | [], _+1 => 0
  | x::xs, k+1 => countAtLeast f xs (k+1) ||| (f x &&& countAtLeast f xs k)

lemma atLeast_spec (f : P → ℕ) (l : List P) (k n : ℕ) (h : n < width) :
    (countAtLeast f l k).testBit n = true ↔ k ≤ (l.filter (fun x => (f x).testBit n)).length := by
  induction l generalizing k with
  | nil => cases k <;> rw [countAtLeast]
           · exact iff_of_true (yes_spec h) (Nat.zero_le _)
           · simp
  | cons x l ih =>
    cases k with
    | zero => rw [countAtLeast]; exact iff_of_true (yes_spec h) (Nat.zero_le _)
    | succ k =>
      rw [countAtLeast,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,ih,ih]
      cases hx : (f x).testBit n <;> simp [hx]
      omega

lemma atLeast_set (l : List P) (hl : l.Nodup) (k : ℕ) (s : Finset P) :
    (countAtLeast bit l k).testBit (pack s.toList) = true ↔ k ≤ (s ∩ l.toFinset).card := by
  have he : (l.filter (fun x => (bit x).testBit (pack s.toList))).toFinset = s ∩ l.toFinset := by
    ext z
    simp [bit_spec _ _ (pack_lt _),pack_mem,and_comm]
  rw [atLeast_spec _ _ _ _ (pack_lt _),← he,List.toFinset_card_of_nodup (hl.filter _)]

lemma atLeast_compl (l : List P) (hl : l.Nodup) (k : ℕ) (s : Finset P) :
    (countAtLeast (fun j => neg (bit j)) l k).testBit (pack s.toList) = true ↔
      k ≤ (l.toFinset \ s).card := by
  have he : (l.filter (fun x => (neg (bit x)).testBit (pack s.toList))).toFinset =
      l.toFinset \ s := by
    ext z
    simp [neg_spec (pack_lt _),bit_spec _ _ (pack_lt _),← Bool.not_eq_true,pack_mem]
  rw [atLeast_spec _ _ _ _ (pack_lt _),← he,List.toFinset_card_of_nodup (hl.filter _)]

end Early.Ramsey.FKR.Bits
