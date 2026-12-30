import Progressions.BoundedIteration

/-! The entire one-parameter affine elimination. The output consists of
one copy of the first direction, two of the second, and so forth. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS

variable {G : Type*} [Fintype G] [AddCommGroup G] {M R T H s : ℕ}

/-- Number of output directions. -/
def width : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * width n + 1

theorem width_succ (n : ℕ) : width n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [width,Nat.pow_succ]; omega

theorem width_eq (n : ℕ) : width n = 2^n - 1 := by have := width_succ n; omega

theorem width_pos [NeZero s] : 0 < width s := by
  cases s with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rw [width]; omega

/-- Number of squarings, including both subtrees. -/
def depth : ℕ → ℕ
  | 0 => 0
  | n+1 => (2*n+1) + (depth n + depth n)

/-- Factor multiplying the one-step loss. It depends only on the number of sides. -/
def cost : ℕ → ℝ
  | 0 => 0
  | n+1 => ((2:ℝ)^depth n+1) * cost n + (2:ℝ)^(depth n+depth n)

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [cost]; positivity

def enumerate (n : ℕ) : Option (Bool × Fin (width n)) ≃ Fin (width (n+1)) :=
  (Equiv.optionCongr ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans
    finProdFinEquiv)).trans (finSuccEquiv _).symm

/-- Which input direction occurs at output position `k`. -/
def index : (n : ℕ) → Fin (width n) → Fin n
  | 0 => fun k => Fin.elim0 k
  | n+1 => fun k => match (enumerate n).symm k with
    | none => 0
    | some p => (index n p.2).succ

theorem index_first (n : ℕ) : index (n+1) (enumerate n none) = 0 := by
  simp only [index,Equiv.symm_apply_apply]

theorem index_copy (n : ℕ) (p : Bool × Fin (width n)) :
    index (n+1) (enumerate n (some p)) = (index n p.2).succ := by
  simp only [index,Equiv.symm_apply_apply]

def moving (A B : Fin s → G) (h : ℤ) (j : Fin s) := affine (A j) (B j) h
def target (T : ℕ) (A B : Fin s → G) (j : Fin (width s)) :=
  fixed T (A (index s j)) (B (index s j))
def sides (M : ℕ) (Q : Fin s → G) (j : Fin s) := line M (Q j)

omit [Fintype G] in
theorem target_shift (A B : Fin s → G) (h : ℤ) :
    target T (moving A B h) B = target T A B := by
  funext j
  exact fixed_shift _ _ _

omit [Fintype G] in
theorem moving_shift (A B : Fin s → G) (h t : ℤ) :
    moving A B (h+t) = moving (moving A B h) B t := by
  funext j
  exact affine_shift _ _ _ _

theorem power_nil {S : Type*} [Fintype S] [Nonempty S] (C : Fin 0 → S → G) (f : G → ℝ) :
    power C f = average f := by
  unfold power cubeForm otherCornerShift
  simp [average_const]

theorem power_cons (Q : Fin (s+1) → G) (f : G → ℝ) :
    power (sides M Q) f =
      power (prepend (line M (Q 0)) (fun j : Fin s => line M (Q j.succ))) f := by
  rw [← power_reindex (finSuccEquiv s).symm]
  congr 1
  funext j
  cases j <;> simp [sides,prepend]

theorem target_cons (A B : Fin (s+1) → G) (f : G → ℝ) :
    power (sides R (target T A B)) f =
    power (prepend (line R (fixed T (A 0) (B 0))) (copies (fun _ =>
      sides R (target T (fun j : Fin s => A j.succ) (fun j => B j.succ))))) f := by
  rw [← power_reindex (enumerate s)]
  congr 1
  funext j
  cases j <;> simp [sides,prepend,target,copies,index_first,index_copy]

/-- Eliminate the common label of any finite affine family, using only
the short interval of length `T` for the labels throughout the recursion. -/
theorem affine_transfer [NeZero T] [NeZero M] [NeZero R] (A B : Fin s → G) :
    Transfers (fun t : Fin T => sides M (moving A B (pick t)))
      (sides R (target T A B)) (depth s) (cost s * stepLoss T M R) := by
  induction s with
  | zero =>
    intro f hf
    change (average (fun t : Fin T => power (sides M (moving A B (pick t))) f)) ^
      (2^(depth 0) : ℕ) ≤ power (sides R (s := 0) (target T A B)) f + _
    simp only [power_nil,average_const,depth,cost,pow_zero,pow_one,zero_mul,add_zero,le_refl]
  | succ s ih =>
    intro f hf
    let A' := fun j : Fin s => A j.succ
    let B' := fun j : Fin s => B j.succ
    have h := (ih A' B').cons (mul_nonneg (cost_nonneg s) stepLoss_nonneg) (A 0) (B 0) f hf
    rw [Fintype.card_fin] at h
    have he : cost (s+1) * stepLoss T M R =
        nextLoss T M R (depth s) (cost s * stepLoss T M R) := by
      rw [cost,nextLoss]
      ring
    rw [target_cons,depth,he]
    simp_rw [power_cons (M := M) (s := s)]
    exact h

/-- Main bounded affine estimate with the full original label interval.
Both the fixed directions and the error constants are independent of the
bounded function. There are exactly `2^s - 1` directions. -/
theorem affine_bound [NeZero T] [NeZero H] [NeZero M] [NeZero R] [NeZero s]
    (A B : Fin s → G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (max (average (fun i : Fin H => power (sides M (moving A B (pick i))) f) -
      2*(T:ℝ)/H) 0) ^ (2^depth s : ℕ) ≤
    power (sides R (target T A B)) f + cost s * stepLoss T M R := by
  let F := fun h => power (sides M (moving A B h)) f
  apply (smooth_parameter (H := H) (T := T) F
    (fun _ => power_nonneg _ _) (fun _ => (le_abs_self _).trans (abs_power_le_one _ _ hf))
    (depth s)).trans
  let Z := power (sides R (target T A B)) f + cost s * stepLoss T M R
  apply le_trans _ (average_const (X := Fin H) Z).le
  apply average_mono
  intro i
  have h := affine_transfer (T := T) (M := M) (R := R) (moving A B (pick i)) B f hf
  rw [target_shift] at h
  simp only [F,moving_shift]
  exact h


/-- The same whole-family estimate with any other fixed directions. The
extra directions may even have a separate sample type. -/
theorem affine_joint [NeZero T] [NeZero H] [NeZero M] [NeZero R] [NeZero s]
    {K U : Type*} [Fintype K] [DecidableEq K] [Fintype U] [Nonempty U]
    (A B : Fin s → G) (D : K → U → G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (max (average (fun i : Fin H => joint (sides M (moving A B (pick i))) D f) -
      2*(T:ℝ)/H) 0) ^ (2^depth s : ℕ) ≤
    joint (sides R (target T A B)) D f + cost s * stepLoss T M R := by
  let F := fun h => joint (sides M (moving A B h)) D f
  apply (smooth_parameter (H := H) (T := T) F
    (fun _ => average_nonneg _ fun _ => power_nonneg _ _)
    (fun _ => (le_abs_self _).trans (joint_unit _ _ _ hf)) (depth s)).trans
  let Z := joint (sides R (target T A B)) D f + cost s * stepLoss T M R
  apply le_trans _ (average_const (X := Fin H) Z).le
  apply average_mono
  intro i
  have h := (affine_transfer (T := T) (M := M) (R := R) (moving A B (pick i)) B).frozen D f hf
  rw [target_shift] at h
  simp only [F,moving_shift]
  exact h

end Progressions.BoundedSplit
