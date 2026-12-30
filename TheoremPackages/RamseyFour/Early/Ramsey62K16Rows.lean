import Early.Ramsey62Basic

/-! Kalbfleisch–Stanton classification of the good 3-colorings of K₁₆.
We work with the three five-cycles around a vertex, as in their
incidence matrices. We enumerate the rectangular blocks directly,
without first identifying the individual color graphs. The rows
below are a finite search space. Each inclusion is kernel checked. -/
open Finset
namespace Early.Ramsey.FKR.K16

abbrev I := Fin 5

structure Five (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  deriving DecidableEq

abbrev Word := Five D
abbrev Matrix := Five Word
abbrev Duo := Word × Word
abbrev Completion := Five Duo

variable {α : Type}

def Five.get (w : Five α) (i : I) : α :=
  match i with
  | 0 => w.a
  | 1 => w.b
  | 2 => w.c
  | 3 => w.d
  | 4 => w.e

def tab (f : I → α) : Five α := ⟨f 0,f 1,f 2,f 3,f 4⟩

@[simp] lemma tab_get (f : I → α) (i : I) : (tab f).get i = f i := by
  fin_cases i <;> rfl

def edge (j k : D) (a b : I) : D :=
  if (a.val+1)%5=b.val ∨ (b.val+1)%5=a.val then j else k

def legal (i j k : D) (w : Word) : Prop :=
  (univ.filter fun a => w.get a=i).card=2 ∧
    ∀ a b : I, a ≠ b → w.get a=w.get b → w.get a ≠ edge j k a b

instance (i j k : D) (w : Word) : Decidable (legal i j k w) := by
  unfold legal
  infer_instance

def rowsAB : List Word :=
  [⟨0,0,1,1,1⟩,
   ⟨0,0,1,1,2⟩,
   ⟨0,0,1,2,1⟩,
   ⟨0,0,2,1,1⟩,
   ⟨0,0,2,1,2⟩,
   ⟨0,1,1,1,0⟩,
   ⟨0,1,1,2,0⟩,
   ⟨0,1,2,1,0⟩,
   ⟨0,2,1,1,0⟩,
   ⟨0,2,1,2,0⟩,
   ⟨1,0,0,1,1⟩,
   ⟨1,0,0,1,2⟩,
   ⟨1,0,0,2,1⟩,
   ⟨1,1,0,0,1⟩,
   ⟨1,1,0,0,2⟩,
   ⟨1,1,1,0,0⟩,
   ⟨1,1,2,0,0⟩,
   ⟨1,2,0,0,1⟩,
   ⟨1,2,0,0,2⟩,
   ⟨1,2,1,0,0⟩,
   ⟨2,0,0,1,1⟩,
   ⟨2,0,0,2,1⟩,
   ⟨2,1,0,0,1⟩,
   ⟨2,1,1,0,0⟩,
   ⟨2,1,2,0,0⟩]

def rowsCA : List Word :=
  [⟨0,0,2,0,2⟩,
   ⟨0,0,2,1,2⟩,
   ⟨0,1,2,0,2⟩,
   ⟨0,2,0,0,2⟩,
   ⟨0,2,0,1,2⟩,
   ⟨0,2,0,2,0⟩,
   ⟨0,2,0,2,1⟩,
   ⟨0,2,1,0,2⟩,
   ⟨0,2,1,1,2⟩,
   ⟨0,2,1,2,0⟩,
   ⟨1,0,2,0,2⟩,
   ⟨1,1,2,0,2⟩,
   ⟨1,2,0,0,2⟩,
   ⟨1,2,0,2,0⟩,
   ⟨1,2,0,2,1⟩,
   ⟨2,0,0,2,0⟩,
   ⟨2,0,0,2,1⟩,
   ⟨2,0,1,2,0⟩,
   ⟨2,0,2,0,0⟩,
   ⟨2,0,2,0,1⟩,
   ⟨2,0,2,1,0⟩,
   ⟨2,0,2,1,1⟩,
   ⟨2,1,0,2,0⟩,
   ⟨2,1,1,2,0⟩,
   ⟨2,1,2,0,0⟩]

def rowsCB : List Word :=
  [⟨0,0,2,1,2⟩,
   ⟨0,1,2,1,2⟩,
   ⟨0,2,1,1,2⟩,
   ⟨0,2,1,2,0⟩,
   ⟨0,2,1,2,1⟩,
   ⟨1,0,2,1,2⟩,
   ⟨1,1,2,0,2⟩,
   ⟨1,1,2,1,2⟩,
   ⟨1,2,0,0,2⟩,
   ⟨1,2,0,1,2⟩,
   ⟨1,2,0,2,1⟩,
   ⟨1,2,1,0,2⟩,
   ⟨1,2,1,1,2⟩,
   ⟨1,2,1,2,0⟩,
   ⟨1,2,1,2,1⟩,
   ⟨2,0,0,2,1⟩,
   ⟨2,0,1,2,1⟩,
   ⟨2,0,2,1,1⟩,
   ⟨2,1,0,2,1⟩,
   ⟨2,1,1,2,0⟩,
   ⟨2,1,1,2,1⟩,
   ⟨2,1,2,0,0⟩,
   ⟨2,1,2,0,1⟩,
   ⟨2,1,2,1,0⟩,
   ⟨2,1,2,1,1⟩]

set_option maxHeartbeats 1000000

lemma rowAB : ∀ a b c d e : D, legal 0 2 0 ⟨a,b,c,d,e⟩ →
    (⟨a,b,c,d,e⟩ : Word) ∈ rowsAB := by decide +kernel

lemma rowCA : ∀ a b c d e : D, legal 2 2 1 ⟨a,b,c,d,e⟩ →
    (⟨a,b,c,d,e⟩ : Word) ∈ rowsCA := by decide +kernel

lemma rowCB : ∀ a b c d e : D, legal 2 2 0 ⟨a,b,c,d,e⟩ →
    (⟨a,b,c,d,e⟩ : Word) ∈ rowsCB := by decide +kernel

end Early.Ramsey.FKR.K16
