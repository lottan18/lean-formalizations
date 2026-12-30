import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Push

/-!
# Hilbert-space coarse/fine approximation and finite energy termination

The projections here are mathlib's actual orthogonal projections onto submodules.
The results do not assert existence of finite scalar partitions approximating
the prime sampling kernels. That is a separate analytic obligation.
-/

namespace PrimeLattice

open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Pythagorean energy increment for nested actual orthogonal projections. -/
theorem projection_energy_increment (U V : Submodule ℝ E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hUV : U ≤ V) (x : E) :
    ‖V.starProjection x‖ ^ 2 - ‖U.starProjection x‖ ^ 2 =
      ‖V.starProjection x - U.starProjection x‖ ^ 2 := by
  have hcomp : U.starProjection (V.starProjection x) = U.starProjection x := by
    exact congrArg (fun f : E →L[ℝ] E ↦ f x)
      (Submodule.starProjection_comp_starProjection_of_le hUV)
  have horth := U.starProjection_inner_eq_zero (V.starProjection x)
    (U.starProjection x) (U.starProjection_apply_mem x)
  rw [hcomp, inner_sub_left, real_inner_self_eq_norm_sq] at horth
  rw [norm_sub_sq_real]
  linarith

/-- Removing an orthogonal projection is a contraction. -/
theorem norm_projection_residual_le (U : Submodule ℝ E)
    [U.HasOrthogonalProjection] (x : E) :
    ‖x - U.starProjection x‖ ≤ ‖x‖ := by
  rw [← U.starProjection_orthogonal_val]
  exact Uᗮ.norm_starProjection_apply_le x

/-- The exact coarse/fine inner-product decomposition. -/
theorem coarseFine_inner_identity (U V : Submodule ℝ E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (x k : E) :
    inner ℝ (x - U.starProjection x) k =
      inner ℝ (x - V.starProjection x) (k - V.starProjection k) +
      inner ℝ (V.starProjection x - U.starProjection x) k := by
  have horth := V.starProjection_inner_eq_zero x (V.starProjection k)
    (V.starProjection_apply_mem k)
  rw [inner_sub_right, horth, sub_zero, ← inner_add_left]
  congr 1
  abel

/-- Coarse/fine approximation, with all analytic approximation assumptions explicit.

`happrox` is the kernel approximation at the fine level.  `hclose` is the
small energy increment.  This is the error calculation in Lemma 4, after
the fine partition has actually been constructed.
-/
theorem coarseFine_inner_bound (U V : Submodule ℝ E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (x k : E) (ξ η L : ℝ) (hx : ‖x‖ ≤ 1)
    (happrox : ‖k - V.starProjection k‖ ≤ ξ)
    (hclose : ‖V.starProjection x - U.starProjection x‖ ≤ η)
    (hkernel : ‖k‖ ≤ L) :
    |inner ℝ (x - U.starProjection x) k| ≤ ξ + L * η := by
  have hres : ‖x - V.starProjection x‖ ≤ 1 :=
    (norm_projection_residual_le V x).trans hx
  have hξ : 0 ≤ ξ := (norm_nonneg _).trans happrox
  have hη : 0 ≤ η := (norm_nonneg _).trans hclose
  have hL : 0 ≤ L := (norm_nonneg _).trans hkernel
  rw [coarseFine_inner_identity U V x k]
  calc
    |inner ℝ (x - V.starProjection x) (k - V.starProjection k) +
        inner ℝ (V.starProjection x - U.starProjection x) k| ≤
        |inner ℝ (x - V.starProjection x) (k - V.starProjection k)| +
        |inner ℝ (V.starProjection x - U.starProjection x) k| := abs_add_le _ _
    _ ≤ ‖x - V.starProjection x‖ * ‖k - V.starProjection k‖ +
        ‖V.starProjection x - U.starProjection x‖ * ‖k‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ 1 * ξ + η * L := by gcongr
    _ = ξ + L * η := by ring

/-- A bounded nonnegative energy cannot increase by more than ε at every stage.

The formulation uses a user-supplied finite budget `T` with `1 < T * ε`,
so it does not hide a choice of an iteration count behind an axiom.
-/
theorem exists_small_energy_increment (a : ℕ → ℝ) (T : ℕ) (ε : ℝ)
    (hzero : 0 ≤ a 0) (hbound : a T ≤ 1) (hbudget : 1 < (T : ℝ) * ε) :
    ∃ j < T, a (j + 1) - a j ≤ ε := by
  by_contra h
  push Not at h
  have hacc : ∀ n, n ≤ T → a 0 + (n : ℝ) * ε ≤ a n := by
    intro n
    induction n with
    | zero => intro hn; simp
    | succ n ih =>
      intro hn
      have hi := ih (by omega)
      have hstep := h n (by omega)
      push_cast
      linarith
  have hfinal := hacc T le_rfl
  linarith

/-- Finite energy termination for a sequence of nested orthogonal projections. -/
theorem exists_small_projection_increment (P : ℕ → Submodule ℝ E)
    [∀ j, (P j).HasOrthogonalProjection]
    (x : E) (T : ℕ) (η : ℝ) (hx : ‖x‖ ≤ 1) (hη : 0 ≤ η)
    (hnested : ∀ j < T, P j ≤ P (j + 1))
    (hbudget : 1 < (T : ℝ) * η ^ 2) :
    ∃ j < T, ‖(P (j + 1)).starProjection x - (P j).starProjection x‖ ≤ η := by
  have hbound : ‖(P T).starProjection x‖ ^ 2 ≤ 1 := by
    have hp := ((P T).norm_starProjection_apply_le x).trans hx
    have hn := norm_nonneg ((P T).starProjection x)
    nlinarith
  obtain ⟨j, hj, hsmall⟩ := exists_small_energy_increment
    (fun j ↦ ‖(P j).starProjection x‖ ^ 2) T (η ^ 2)
    (sq_nonneg _) hbound hbudget
  refine ⟨j, hj, ?_⟩
  rw [projection_energy_increment (P j) (P (j + 1)) (hnested j hj) x] at hsmall
  nlinarith [norm_nonneg ((P (j + 1)).starProjection x - (P j).starProjection x)]

/-- Strong coarse/fine approximation for a finite refinement sequence.

This establishes the complete Hilbert-space energy step of Lemma 4.
Its input `happrox` is precisely the simultaneous kernel-approximation
conclusion that must be obtained separately from Lemma 3.  No existence
of such a sequence is asserted without this input.
-/
theorem exists_strong_coarse_fine (P : ℕ → Submodule ℝ E)
    [∀ j, (P j).HasOrthogonalProjection]
    (kernels : ℕ → Set E) (x : E) (T : ℕ) (ξ η L : ℝ)
    (hx : ‖x‖ ≤ 1) (hη : 0 ≤ η)
    (hnested : ∀ j < T, P j ≤ P (j + 1))
    (hbudget : 1 < (T : ℝ) * η ^ 2)
    (hkernel : ∀ j < T, ∀ k ∈ kernels j, ‖k‖ ≤ L)
    (happrox : ∀ j < T, ∀ k ∈ kernels j,
      ‖k - (P (j + 1)).starProjection k‖ ≤ ξ) :
    ∃ j < T, ∀ k ∈ kernels j,
      |inner ℝ (x - (P j).starProjection x) k| ≤ ξ + L * η := by
  obtain ⟨j, hj, hclose⟩ :=
    exists_small_projection_increment P x T η hx hη hnested hbudget
  refine ⟨j, hj, ?_⟩
  intro k hk
  exact coarseFine_inner_bound (P j) (P (j + 1)) x k ξ η L hx
    (happrox j hj k hk) hclose (hkernel j hj k hk)

end

end PrimeLattice
