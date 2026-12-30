import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith

/-! # Verification of reverse unit propagations

A clause is a natural number whose set bits name its literals.
The invariant of the traversal is that no literal in the current mask
can be true. References are restricted to earlier proved clauses.
This checker is used only to prove the finite Ramsey case exclusions. -/
namespace Early.Ramsey.RUP

def opp (i : ℕ) := if i%2 = 0 then i+1 else i-1

def Holds (P : ℕ → Prop) (c : ℕ) : Prop :=
  ∃ i, c.testBit i = true ∧ P i

def Before (P : ℕ → Prop) (db : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i, i < k → Holds P (db i)

def check (db : ℕ → ℕ) (k : ℕ) (F : ℕ) : List ℕ → Bool
  | [] => false
  | h :: tail =>
    let j := h % 65536
    let l := h / 65536
    let C := db j
    decide (j < k) &&
      (decide (C &&& F = C) ||
        (decide (C &&& (F ||| 2^l) = C) && check db k (F ||| 2^(opp l)) tail))

def run (db : ℕ → ℕ) (k : ℕ) : List (List ℕ) → Bool
  | [] => true
  | h :: hs => check db k (db k) h && run db (k+1) hs

variable {P : ℕ → Prop} {db : ℕ → ℕ} {k : ℕ}

theorem inside {C F : ℕ} (h : C &&& F = C) {i : ℕ}
    (hi : C.testBit i = true) : F.testBit i = true := by
  have he := congrArg (fun n => Nat.testBit n i) h
  simpa [Nat.testBit_and,hi] using he

theorem sound (dual : ∀ i, P i → ¬ P (opp i)) (old : Before P db k)
    {F : ℕ} {steps : List ℕ} (ok : check db k F steps = true) : Holds P F := by
  induction steps generalizing F with
  | nil => simp [check] at ok
  | cons h tail ih =>
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨i,hi,hp⟩ := old _ ok.1
    rcases ok.2 with he|⟨he,hh⟩
    · exact ⟨i,inside he hi,hp⟩
    have ht := inside he hi
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ht
    rcases ht with ht|ht
    · exact ⟨i,ht,hp⟩
    obtain ⟨j,hj,hp'⟩ := ih hh
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with hj|hj
    · exact ⟨j,hj,hp'⟩
    subst i
    subst j
    exact (dual _ hp hp').elim

theorem extend (dual : ∀ i, P i → ¬ P (opp i)) (old : Before P db k)
    {steps : List (List ℕ)} (ok : run db k steps = true) :
    Before P db (k+steps.length) := by
  induction steps generalizing k with
  | nil => exact old
  | cons h tail ih =>
    simp only [run,Bool.and_eq_true] at ok
    have new : Before P db (k+1) := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
      · exact old i h
      exact sound dual old ok.1
    rw [List.length_cons,show k+(tail.length+1) = k+1+tail.length by omega]
    exact ih new ok.2

end Early.Ramsey.RUP
