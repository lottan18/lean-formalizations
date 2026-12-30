import Progressions.BoundedShift

/-! Eliminate one direction affine in a single finite interval parameter.
The first loss is the exact mass of the diagonal, the second comes from
translating the merged samples. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS

variable {G J S K : Type*} [Fintype G] [AddCommGroup G] [Fintype J] [DecidableEq J]
  [Fintype S] [Nonempty S] [Fintype K] [DecidableEq K] {M R T H : ℕ}

def shiftLoss (T M R : ℕ) := 8 * (T.factorial:ℝ) * R / M
def stepLoss (T M R : ℕ) := shiftLoss T M R + 1 / (T:ℝ)

theorem stepLoss_nonneg : 0 ≤ stepLoss T M R := by unfold stepLoss shiftLoss; positivity

theorem diagonal [NeZero T] :
    average (fun t : Bool → Fin T => if t true = t false then (1:ℝ) else 0) = 1 / (T:ℝ) := by
  rw [← average_equiv (Equiv.boolArrowEquivProd _).symm,av_prod]
  change average (fun i : Fin T => average (fun j : Fin T => if j = i then (1:ℝ) else 0)) = _
  have h (i : Fin T) : average (fun j : Fin T => if j = i then (1:ℝ) else 0) = 1 / (T:ℝ) := by
    simp [average]
  simp only [h,average_const]

theorem box_bounded {U : Type*} [Fintype U] [Nonempty U]
    (d : U → G) (C : J → S → G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    boxPower (uniformWeight U) d C f ≤ 1 := by
  rw [freeze]
  exact (le_abs_self _).trans (abs_average_le_one _ fun _ =>
    abs_power_le_one C _ (delta_bound f hf _))

theorem average_replace [NeZero T] [NeZero M] [NeZero R] (A B : G)
    (C : (Bool → Fin T) → J → S → G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    average (fun t : Bool → Fin T => boxPower (uniformWeight (Fin M × Fin M))
      (difference (fun b => line M (affine A B (pick (t b))))) (C t) f) ≤
    average (fun t => boxPower (uniformWeight (Fin R))
      (line R (fixed T A B)) (C t) f) + stepLoss T M R := by
  rw [stepLoss,← diagonal,← average_const (X := Bool → Fin T) (shiftLoss T M R),
    ← average_add,← average_add]
  apply average_mono
  intro t
  by_cases h : t true = t false
  · rw [if_pos h]
    apply (box_bounded _ _ _ hf).trans
    exact (le_add_of_nonneg_left (by unfold shiftLoss; positivity : 0 ≤ shiftLoss T M R)).trans
      (le_add_of_nonneg_left (boxPower_nonneg _ _ _ _))
  · rw [if_neg h,add_zero]
    exact affine_replace A B t h (C t) f hf

/-- The analytic part of a single elimination. Only the chosen direction
needs to be affine. All other directions may depend arbitrarily on the label. -/
theorem affine_step [NeZero T] [NeZero M] [NeZero R] (A B : G)
    (C : Fin T → J → S → G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (average (fun t => boxPower (uniformWeight (Fin M))
      (line M (affine A B (pick t))) (C t) f)) ^ (2^(2 * Fintype.card J + 1) : ℕ) ≤
    average (fun t : Bool → Fin T => boxPower (uniformWeight (Fin R))
      (line R (fixed T A B)) (copies (fun b => C (t b))) f) + stepLoss T M R :=
  (split (fun t => line M (affine A B (pick t))) C f hf).trans
    (average_replace A B _ f hf)

theorem affine_step_frozen [NeZero T] [NeZero M] [NeZero R] (A B : G)
    (C : Fin T → J → S → G) (D : K → S → G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (average (fun t => boxPower (uniformWeight (Fin M))
      (line M (affine A B (pick t))) (Sum.elim (C t) D) f)) ^ (2^(2 * Fintype.card J + 1) : ℕ) ≤
    average (fun t : Bool → Fin T => boxPower (uniformWeight (Fin R))
      (line R (fixed T A B)) (Sum.elim (copies (fun b => C (t b))) D) f) + stepLoss T M R :=
  (split_frozen (fun t => line M (affine A B (pick t))) C D f hf).trans
    (average_replace A B _ f hf)

omit [Fintype G] in
theorem fixed_shift (A B : G) (h : ℤ) : fixed T (affine A B h) B = fixed T A B := by
  classical
  by_cases hb : B = 0 <;> simp [affine,fixed,leading,hb]

omit [Fintype G] in
theorem affine_shift (A B : G) (h t : ℤ) : affine A B (h+t) = affine (affine A B h) B t := by
  simp only [affine,add_smul,add_assoc]

/-- Replace the parameter by `h+t` once, with a short independent interval
of length `T`. Jensen then permits a pointwise bound for each fixed `h`. -/
theorem smooth_parameter [NeZero H] [NeZero T] (F : ℤ → ℝ) (hF : ∀ h, 0 ≤ F h)
    (hu : ∀ h, F h ≤ 1) (n : ℕ) :
    (max (average (fun i : Fin H => F (pick i)) - 2*(T:ℝ)/H) 0) ^ (2^n : ℕ) ≤
      average (fun i : Fin H =>
        (average (fun t : Fin T => F (pick i + pick t))) ^ (2^n : ℕ)) := by
  apply le_trans _ (dyadic_jensen _ _)
  apply pow_le_pow_left₀ (le_max_right _ _)
  apply max_le _ (average_nonneg _ fun _ => average_nonneg _ fun _ => hF _)
  rw [average_comm (fun i : Fin H => fun t : Fin T => F (pick i + pick t))]
  have h := average_close (fun t : Fin T => shifted_mean (M := H)
    (pick_bound t) F (fun i => by rw [abs_of_nonneg (hF i)]; exact hu i))
  rw [average_const] at h
  exact sub_le_comm.mp (le_trans (le_abs_self _) h)

/-- The one-step estimate with the original parameter interval intact.
The marked direction is independent of `h`, `t₀` and `t₁`. -/
theorem affine_eliminate [NeZero H] [NeZero T] [NeZero M] [NeZero R]
    (A B : G) (C : ℤ → J → S → G) (D : K → S → G) (f : G → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    (max (average (fun i : Fin H => boxPower (uniformWeight (Fin M))
      (line M (affine A B (pick i))) (Sum.elim (C (pick i)) D) f) - 2*(T:ℝ)/H) 0) ^
      (2^(2 * Fintype.card J + 1) : ℕ) ≤
    average (fun i : Fin H => average (fun t : Bool → Fin T =>
      boxPower (uniformWeight (Fin R)) (line R (fixed T A B))
        (Sum.elim (copies (fun b => C (pick i + pick (t b)))) D) f)) + stepLoss T M R := by
  let F := fun h => boxPower (uniformWeight (Fin M))
    (line M (affine A B h)) (Sum.elim (C h) D) f
  apply (smooth_parameter (H := H) (T := T) F (fun _ => boxPower_nonneg _ _ _ _)
    (fun _ => box_bounded _ _ _ hf) _).trans
  rw [← average_const (X := Fin H) (stepLoss T M R),← average_add]
  apply average_mono
  intro i
  let h := pick i
  have hs := affine_step_frozen (T := T) (M := M) (R := R)
    (affine A B h) B (fun t => C (h + pick t)) D f hf
  rw [fixed_shift] at hs
  simp only [F,affine_shift]
  exact hs

end Progressions.BoundedSplit
