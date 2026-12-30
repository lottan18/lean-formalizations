import Progressions.RepairedInput
import Progressions.PET
import Mathlib.Logic.Equiv.Fin.Basic

/-! Terminal slopes and a fixed list of repeated integer coefficients. -/
noncomputable section
namespace Progressions.Reference
open PET MvPolynomial
variable {m s d t V H N : ℕ}

abbrev Slopes (s d : ℕ) := Fin s → Fin d → PET.R

structure Eligible (m V : ℕ) (Q : Slopes s d) : Prop where
  good : ∀ j, Good m (Q j)
  nonzero : ∀ j, ∃ i, Q j i ≠ 0
  small : ∀ j i u, |coeff u (Q j i)| ≤ (V:ℤ)

def Selection (Q : Slopes s d) (μ : Fin s → Mon) :=
  ∀ j i, coeff (μ j) (Q j i) ≠ 0

theorem Eligible.select {Q : Slopes s d} (h : Eligible m V Q) :
    ∃ μ, Selection Q μ := by
  have h1 (j : Fin s) : ∃ u, ∀ i, coeff u (Q j i) ≠ 0 := by
    obtain ⟨i,hi⟩ := h.nonzero j
    have ha : ∃ u, coeff u (Q j i) ≠ 0 := by
      by_contra! hk
      apply hi
      ext u
      rw [hk,coeff_zero]
    obtain ⟨u,hu⟩ := ha
    exact ⟨u,(h.good j i u hu).2⟩
  exact Classical.axiomOfChoice h1

theorem Eligible.ne {Q : Slopes s d} (h : Eligible m V Q) (j : Fin s) (i : Fin d) :
    Q j i ≠ 0 := by
  obtain ⟨μ,hμ⟩ := h.select
  intro hz
  exact hμ j i (by rw [hz,coeff_zero])

def sample (a : Fin m → Fin H) (i : ℕ) : ℤ :=
  if hi : i < m then (a ⟨i,hi⟩).val + (1:ℤ) else 0

def variableBox (N H m : ℕ) (Q : Slopes s d) (a : Fin m → Fin H)
    (j : Fin s) (i : Fin d) : ZMod N :=
  (MvPolynomial.eval (sample a) (Q j i) : ℤ)

def repeated (t : ℕ) (Q : Slopes s d) (μ : Fin s → Mon) (l : Fin (s*t)) (i : Fin d) : ℤ :=
  let j := (finProdFinEquiv.symm l : Fin s × Fin t).1
  coeff (μ j) (Q j i)

def fixedBox (N t : ℕ) (Q : Slopes s d) (μ : Fin s → Mon) (l : Fin (s*t)) (i : Fin d) :
    ZMod N := (repeated t Q μ l i : ℤ)

theorem Selection.ne {Q : Slopes s d} {μ : Fin s → Mon} (h : Selection Q μ)
    (l : Fin (s*t)) (i : Fin d) : repeated t Q μ l i ≠ 0 := h _ _

end Progressions.Reference
