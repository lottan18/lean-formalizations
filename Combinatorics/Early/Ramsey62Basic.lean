import Early.Ramsey
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Four colors and triangles

The finite input to Corollary 7.2 of arXiv:2108.08410 is the bound proved by
Fettes, Kramer and Radziszowski, *Ars Combinatoria* 72 (2004), 41–63.
We use the labels for the two critical colorings in Tatarevic,
arXiv:2610.36648v2, §2.1 and the accompanying template description.
These definitions and proofs are independent of the external SAT results there.
-/

open Finset
namespace Early.Ramsey.FKR

abbrev P := Fin 16
abbrev D := Fin 3
abbrev V := Fin 62
abbrev C := Fin 4
abbrev Host := V → V → C

/-- Values on the diagonal are immaterial. -/
structure Good {α β : Type} (c : α → α → β) : Prop where
  symm : ∀ x y, c x y = c y x
  mono : ∀ {x y z}, x ≠ y → x ≠ z → y ≠ z → c x y = c x z → c x y ≠ c y z

/-- The three difference classes of the untwisted coloring. -/
def base (d : ℕ) : D :=
  if d = 1 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 15 then 0
  else if d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 11 ∨ d = 13 then 1 else 2

def twistLeft (x : P) : Prop := x = 1 ∨ x = 2 ∨ x = 8 ∨ x = 11
def twistRight (x : P) : Prop := x = 5 ∨ x = 6 ∨ x = 12 ∨ x = 15
instance (x : P) : Decidable (twistLeft x) := by unfold twistLeft; infer_instance
instance (x : P) : Decidable (twistRight x) := by unfold twistRight; infer_instance

/-- False denotes U and true denotes T. -/
def table (t : Bool) (x y : P) : D :=
  let j := base (x.val ^^^ y.val)
  if t ∧ (twistLeft x ∧ twistRight y ∨ twistLeft y ∧ twistRight x) then
    if j = 1 then 2 else 1
  else j

def Represented {α : Type} (c : α → α → D) : Prop :=
  ∃ (t : Bool) (f : α ↪ P) (p : Equiv.Perm D), ∀ x y, x ≠ y → c x y = p (table t (f x) (f y))

def N (c : Host) (i : C) (x : V) : Finset V := univ.filter fun y => x ≠ y ∧ c x y = i
def deg (c : Host) (i : C) (x : V) := (N c i x).card
def A (c : Host) (i : C) (x y : V) := N c i x ∩ N c i y

@[simp] lemma mem_N {c : Host} {i : C} {x y : V} :
    y ∈ N c i x ↔ x ≠ y ∧ c x y = i := by simp [N]

end Early.Ramsey.FKR
