import Early.Ramsey
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Balaji, Lamb, Lott, Patel, Rice, Singh and Ward, arXiv:2108.08410v2

A state x has coordinates xᵢ = kᵢ − 2. We keep coordinates equal to zero
in the ambient type. Removing them from the active set implements the
rule to ignore 2s in Proposition 2.6 and Definition 3.1(ii). -/

noncomputable section
open Finset
namespace Early.Ramsey

variable {r : ℕ}
abbrev State (r : ℕ) := Fin r → ℕ

def active (x : State r) := univ.filter fun i => 0 < x i
def size (x : State r) := ∑ i, x i
def down (x : State r) (i : Fin r) : State r :=
  fun j => if j = i then x j - 1 else x j

def diag (r d : ℕ) : State r := fun _ => d
def mark (S : Finset (Fin r)) : State r := fun i => if i ∈ S then 1 else 0

variable {x y : State r} {i j : Fin r} {S : Finset (Fin r)} {d : ℕ}

@[simp] lemma mem_active : i ∈ active x ↔ 0 < x i := by simp [active]
@[simp] lemma down_self (x : State r) (i) : down x i i = x i - 1 := by simp [down]
@[simp] lemma down_ne (h : j ≠ i) (x : State r) : down x i j = x j := by simp [down,h]
@[simp] lemma diag_apply (r d : ℕ) (i) : diag r d i = d := rfl

lemma down_le (x : State r) (i) : down x i ≤ x := by
  intro j
  by_cases hj : j = i
  · subst j; exact (down_self x i).le.trans (Nat.sub_le _ _)
  exact (down_ne hj _).le

lemma active_mono (h : x ≤ y) : active x ⊆ active y :=
  fun i hi => mem_active.mpr ((mem_active.mp hi).trans_le (h i))

lemma active_down_subset (x : State r) (i) : active (down x i) ⊆ active x :=
  active_mono (down_le _ _)

lemma active_down (h : 1 < x i) : active (down x i) = active x := by
  ext j
  by_cases hj : j = i
  · subst j
    simp only [mem_active,down_self]
    omega
  simp [hj]

lemma active_erase (h : x i = 1) : active (down x i) = (active x).erase i := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [h]
  simp [hj]

lemma active_size_lower (hi : i ∈ active x) :
    (active x).card ≤ (active (down x i)).card + 1 := by
  have hsub : (active x).erase i ⊆ active (down x i) := by
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    exact mem_active.mpr (by rw [down_ne hne]; exact mem_active.mp hj')
  have h := card_le_card hsub
  rw [card_erase_of_mem hi] at h
  omega

lemma sum_active (x : State r) : ∑ i ∈ active x, x i = size x := by
  unfold size
  exact sum_subset (subset_univ _) fun i _ hi => by simpa using hi

lemma size_down (hi : i ∈ active x) : size (down x i) + 1 = size x := by
  unfold size
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ x (mem_univ i),down_self]
  have hh : ∑ j ∈ univ.erase i, down x i j = ∑ j ∈ univ.erase i, x j :=
    sum_congr rfl fun j hj => down_ne (mem_erase.mp hj).1 x
  rw [hh]
  have := mem_active.mp hi
  omega

lemma size_down_lt (hi : i ∈ active x) : size (down x i) < size x :=
  Nat.lt_of_succ_le (size_down hi).le

lemma size_single (h : active x = {i}) : size x = x i := by
  rw [← sum_active,h,sum_singleton]

lemma eq_zero_of_active_empty (h : (active x).card = 0) : x = 0 := by
  ext i
  have hin : i ∉ active x := by simp [card_eq_zero.mp h]
  simpa using hin

@[simp] lemma active_diag (r : ℕ) (hd : 0 < d) : active (diag r d) = univ := by
  ext
  simp [hd]

@[simp] lemma size_diag (r d : ℕ) : size (diag r d) = r*d := by
  simp [size]

@[simp] lemma mark_in (hi : i ∈ S) : mark S i = 1 := if_pos hi
@[simp] lemma mark_out (hi : i ∉ S) : mark S i = 0 := if_neg hi

@[simp] lemma active_mark (S : Finset (Fin r)) : active (mark S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

@[simp] lemma size_mark (S : Finset (Fin r)) : size (mark S) = S.card := by
  rw [← sum_active,active_mark]
  simp [mark]

@[simp] lemma mark_univ (r : ℕ) : mark (univ : Finset (Fin r)) = diag r 1 := by
  ext
  simp

lemma down_mark (S : Finset (Fin r)) (i : Fin r) :
    down (mark S) i = mark (S.erase i) := by
  ext j
  by_cases hj : j = i
  · subst j; by_cases hi : i ∈ S <;> simp [hi]
  simp [mark,hj]

end Early.Ramsey
