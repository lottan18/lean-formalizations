import Progressions.PET
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Fintype.BigOperators
/-! The bounded potential from the author's previous PETUniformDescent
and PETPolynomialSystems modules. Here only the abstract order is needed. -/
noncomputable section
namespace Progressions.PET
def WeightLT (D : ℕ) (u v : Fin D → ℕ) : Prop :=
  Pi.Lex (fun i j : Fin D => i < j) (fun {_} (a b : ℕ) => a < b) u v

theorem weightLT_wellFounded (D : ℕ) : WellFounded (WeightLT D) :=
  Pi.Lex.wellFounded (fun i j : Fin D => i < j) (fun _ => Nat.lt_wfRel.wf)

abbrev BudgetState (D : ℕ) := ℕ × (Fin D → ℕ)

def boundedStates (D q : ℕ) : Finset (BudgetState D) :=
  (Finset.range (q + 1)).product (Fintype.piFinset fun _ : Fin D => Finset.range (q + 1))

theorem mem_boundedStates {D q : ℕ} (s : BudgetState D) :
    s ∈ boundedStates D q ↔ s.1 ≤ q ∧ ∀ i, s.2 i ≤ q := by
  simp [boundedStates]

def children {D : ℕ} (growth : ℕ → ℕ) (s : BudgetState D) : Finset (BudgetState D) := by
  classical
  exact (boundedStates D (growth s.1)).filter fun t => WeightLT D t.2 s.2

theorem mem_children {D : ℕ} (growth : ℕ → ℕ) (s t : BudgetState D) :
    t ∈ children growth s ↔
      t.1 ≤ growth s.1 ∧ (∀ i, t.2 i ≤ growth s.1) ∧ WeightLT D t.2 s.2 := by
  classical
  simp [children, mem_boundedStates, and_assoc]

theorem budgetWF (D : ℕ) : WellFounded (fun t s : BudgetState D => WeightLT D t.2 s.2) :=
  (weightLT_wellFounded D).onFun

/-- This natural potential dominates complexity and strictly decreases along
every permitted branch, simultaneously for all polynomial coefficients. -/
def potential {D : ℕ} (growth : ℕ → ℕ) : BudgetState D → ℕ :=
  (budgetWF D).fix fun s rec => s.1 + 1 +
    (children growth s).attach.sum (fun t => rec t.1 ((mem_children growth s t.1).mp t.2).2.2)

theorem potential_eq {D : ℕ} (growth : ℕ → ℕ) (s : BudgetState D) :
    potential growth s = s.1 + 1 +
      (children growth s).attach.sum (fun t => potential growth t.1) := by
  rw [potential, WellFounded.fix_eq]

theorem complexity_lt_potential {D : ℕ} (growth : ℕ → ℕ) (s : BudgetState D) :
    s.1 < potential growth s := by
  rw [potential_eq]
  omega

theorem potential_child_lt {D : ℕ} (growth : ℕ → ℕ) (s t : BudgetState D)
    (ht : t ∈ children growth s) : potential growth t < potential growth s := by
  rw [potential_eq growth s]
  have hle : potential growth t ≤
      (children growth s).attach.sum (fun u => potential growth u.1) := by
    exact Finset.single_le_sum (fun u _ => Nat.zero_le (potential growth u.1))
      (Finset.mem_attach _ ⟨t, ht⟩)
  omega

/-- The initial bound is chosen using a finite set of ranks and complexities.
It does not depend on an ambient modulus, functions, offsets, or coefficients. -/
def uniformBound (D q : ℕ) (growth : ℕ → ℕ) : ℕ :=
  (boundedStates D q).sup (potential growth)

theorem potential_le_uniformBound {D q : ℕ} (growth : ℕ → ℕ) (s : BudgetState D)
    (hs : s.1 ≤ q) (hw : ∀ i, s.2 i ≤ q) :
    potential growth s ≤ uniformBound D q growth := by
  exact Finset.le_sup ((mem_boundedStates s).mpr ⟨hs, hw⟩)

/-- Along a concrete finite chain, potential plus elapsed length decreases.
In particular there is no hidden dependence of the number of PET steps on N. -/
theorem trajectory_bound {D q T : ℕ} (growth : ℕ → ℕ)
    (s : Fin (T + 1) → BudgetState D)
    (hsize : (s 0).1 ≤ q) (hrank : ∀ i, (s 0).2 i ≤ q)
    (hstep : ∀ j : Fin T, s j.succ ∈ children growth (s j.castSucc)) :
    T ≤ uniformBound D q growth ∧ ∀ j, (s j).1 < uniformBound D q growth := by
  have hdecrease : ∀ j : Fin (T + 1),
      potential growth (s j) + j.val ≤ potential growth (s 0) := by
    intro j
    refine Fin.induction ?_ (fun k hk => ?_) j
    · simp
    · have hd := potential_child_lt growth (s k.castSucc) (s k.succ) (hstep k)
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  have hi := potential_le_uniformBound growth (s 0) hsize hrank
  constructor
  · have hh := hdecrease (Fin.last T)
    simp only [Fin.val_last] at hh
    omega
  · intro j
    have hlow := complexity_lt_potential growth (s j)
    have hj := hdecrease j
    omega


end Progressions.PET
