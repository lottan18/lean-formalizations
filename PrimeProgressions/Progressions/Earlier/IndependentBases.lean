import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# The exact independent-base reduction

These are equalities of normalized finite sums, not assumptions on prime
correlations. Arbitrary translations of each base are allowed.
-/

namespace PrimeLattice.IndependentBases
open scoped BigOperators

noncomputable def average {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card X : ℝ)

theorem average_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → ℝ) :
    average (fun x => f (e x)) = average f := by
  unfold average
  rw [e.sum_comp f, Fintype.card_congr e]

theorem average_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) :
    average (fun _ : X => c) = c := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [average, hcard]

theorem average_add_left {G : Type*} [AddGroup G] [Fintype G]
    (a : G) (f : G → ℝ) :
    average (fun x => f (a + x)) = average f := by
  exact average_equiv (Equiv.addLeft a) f

theorem average_coordinate_translate
    {I G : Type*} [Fintype I] [DecidableEq I] [AddGroup G] [Fintype G]
    (b : I → G) (f : (I → G) → ℝ) :
    average (fun v : I → G => f (fun i => b i + v i)) = average f := by
  exact average_equiv (Equiv.piCongrRight fun i => Equiv.addLeft (b i)) f

/-- Introducing a common cyclic base leaves every independent-base average
exactly unchanged. No pseudorandomness or nondegeneracy hypothesis is involved. -/
theorem independent_base_identity
    {I G : Type*} [Fintype I] [DecidableEq I] [AddGroup G] [Fintype G]
    (f : (I → G) → ℝ) :
    average (fun n : G =>
      average (fun v : I → G => f (fun i => n + v i))) = average f := by
  have hinner (n : G) :
      average (fun v : I → G => f (fun i => n + v i)) = average f :=
    average_coordinate_translate (fun _ => n) f
  simp_rw [hinner]
  exact average_const _

/-- Rebase at a marked coordinate by an arbitrary parameter-dependent shift. -/
theorem parameter_rebase_identity
    {R I G : Type*} [Fintype R] [Fintype I] [DecidableEq I] [AddGroup G] [Fintype G]
    (shift : R → I → G) (F : R → (I → G) → ℝ) :
    average (fun r => average (fun a : I → G => F r (fun i => shift r i + a i))) =
      average (fun r => average (F r)) := by
  congr 1
  funext r
  exact average_coordinate_translate (shift r) (F r)

end PrimeLattice.IndependentBases
