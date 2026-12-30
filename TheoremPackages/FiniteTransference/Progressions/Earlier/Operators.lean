import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

/-!
# Exact finite weighted Gram identities

These results are algebraic identities over arbitrary finite coordinate spaces.
Weights may be normalized probabilities, but normalization and positivity are
not needed for the identities.  No scalar transference, Schatten compactness,
or finite partition approximation is assumed or claimed in this file.
-/

namespace PrimeLattice

open scoped BigOperators

noncomputable section

variable {A R : Type*} [Fintype A] [Fintype R]

/-- A finite weighted averaging operator, evaluated on the constant function one. -/
def weightedKernel (w : R → ℝ) (F : A → R → ℝ) (a : A) : ℝ :=
  ∑ r, w r * F a r

/-- The Gram kernel uses the output/root weight exactly once. -/
def weightedGram (μ : A → ℝ) (F : A → R → ℝ) (r s : R) : ℝ :=
  ∑ a, μ a * F a r * F a s

/-- Expanding a squared sampling kernel produces its weighted Gram average. -/
theorem weightedKernel_sq (μ : A → ℝ) (w : R → ℝ) (F : A → R → ℝ) :
    (∑ a, μ a * (weightedKernel w F a) ^ 2) =
      ∑ r, ∑ s, w r * w s * weightedGram μ F r s := by
  classical
  simp only [weightedKernel, weightedGram, pow_two,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro a ha
  ring

omit [Fintype A] in
/-- A genuine linear map commutes with the finite parameter average. -/
theorem linearMap_weightedKernel (P : (A → ℝ) →ₗ[ℝ] (A → ℝ))
    (w : R → ℝ) (F : A → R → ℝ) :
    P (weightedKernel w F) =
      weightedKernel w (fun a r ↦ P (fun a ↦ F a r) a) := by
  classical
  have hfun : weightedKernel w F = ∑ r, w r • (fun a ↦ F a r) := by
    ext a
    simp [weightedKernel]
  rw [hfun, map_sum]
  ext a
  simp [weightedKernel]

section TwoCoordinates

variable {B : Type*} [Fintype B]

def twoCoordinateKernel (w : R → ℝ) (F : A → R → ℝ) (G : B → R → ℝ)
    (a : A) (b : B) : ℝ :=
  weightedKernel w (fun a r ↦ F a r * G b r) a

omit [Fintype A] [Fintype B] in
/-- Applying a scalar projection to a tensor sampler replaces that scalar factor.

This is valid for any linear map, hence in particular for conditional expectations
onto finite partitions.  It provides the residual operator in equation (27).
-/
theorem twoCoordinate_residual (P : (A → ℝ) →ₗ[ℝ] (A → ℝ))
    (w : R → ℝ) (F : A → R → ℝ) (G : B → R → ℝ) (a : A) (b : B) :
    twoCoordinateKernel w F G a b - P (fun a ↦ twoCoordinateKernel w F G a b) a =
      twoCoordinateKernel w (fun a r ↦ F a r - P (fun a ↦ F a r) a) G a b := by
  classical
  have hp (r : R) : P (fun a ↦ F a r * G b r) =
      fun a ↦ P (fun a ↦ F a r) a * G b r := by
    have hfun : (fun a ↦ F a r * G b r) = G b r • (fun a ↦ F a r) := by
      ext a
      simp [mul_comm]
    rw [hfun, map_smul]
    ext a
    simp [mul_comm]
  change weightedKernel w (fun a r ↦ F a r * G b r) a -
    P (weightedKernel w (fun a r ↦ F a r * G b r)) a = _
  rw [linearMap_weightedKernel]
  simp only [hp, twoCoordinateKernel, weightedKernel, sub_mul, mul_sub,
    Finset.sum_sub_distrib]

omit [Fintype R] in
/-- Two-coordinate form of the independent-coordinate Gram factorization. -/
theorem twoCoordinate_gram_factor (μ : A → ℝ) (ν : B → ℝ)
    (F : A → R → ℝ) (G : B → R → ℝ) (r s : R) :
    weightedGram (fun x : A × B ↦ μ x.1 * ν x.2)
      (fun x t ↦ F x.1 t * G x.2 t) r s =
      weightedGram μ F r s * weightedGram ν G r s := by
  classical
  simp only [weightedGram, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem twoCoordinate_gram_sq (μ : A → ℝ) (ν : B → ℝ) (w : R → ℝ)
    (F : A → R → ℝ) (G : B → R → ℝ) :
    (∑ a, ∑ b, μ a * ν b * (twoCoordinateKernel w F G a b) ^ 2) =
      ∑ r, ∑ s, w r * w s * (weightedGram μ F r s * weightedGram ν G r s) := by
  classical
  have h := weightedKernel_sq (fun x : A × B ↦ μ x.1 * ν x.2) w
    (fun x r ↦ F x.1 r * G x.2 r)
  simpa only [Fintype.sum_prod_type, twoCoordinateKernel, weightedKernel,
    twoCoordinate_gram_factor] using h

/-- The squared tensor residual equals the Gram product, with no assumed identity. -/
theorem twoCoordinate_residual_gram_sq (P : (A → ℝ) →ₗ[ℝ] (A → ℝ))
    (μ : A → ℝ) (ν : B → ℝ) (w : R → ℝ)
    (F : A → R → ℝ) (G : B → R → ℝ) :
    (∑ a, ∑ b, μ a * ν b *
      (twoCoordinateKernel w F G a b -
        P (fun a ↦ twoCoordinateKernel w F G a b) a) ^ 2) =
      ∑ r, ∑ s, w r * w s *
        (weightedGram μ (fun a t ↦ F a t - P (fun a ↦ F a t) a) r s *
          weightedGram ν G r s) := by
  simp only [twoCoordinate_residual]
  exact twoCoordinate_gram_sq μ ν w _ G

end TwoCoordinates

section Tensor

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : I → Type*} [∀ i, Fintype (X i)]

/-- The product root measure on a finite product of coordinate spaces. -/
def productWeight (μ : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ :=
  ∏ i, μ i (x i)

/-- A tensor sample shares its parameter across all scalar coordinates. -/
def tensorKernel (w : R → ℝ) (F : ∀ i, X i → R → ℝ)
    (x : ∀ i, X i) : ℝ :=
  ∑ r, w r * ∏ i, F i (x i) r

omit [Fintype R] in
/-- Independent coordinate integration factors the tensor Gram kernel. -/
theorem tensorGram_factor (μ : ∀ i, X i → ℝ) (F : ∀ i, X i → R → ℝ)
    (r s : R) :
    weightedGram (productWeight μ) (fun x t ↦ ∏ i, F i (x i) t) r s =
      ∏ i, weightedGram (μ i) (F i) r s := by
  classical
  simp only [weightedGram, productWeight]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.prod_mul_distrib]

/-- The finite-sum tensor Gram identity underlying equation (27).

The factors can be signed.  In particular, one coordinate factor may be the
residual of a genuine linear projection; no positivity is used in this identity.
-/
theorem tensorGram_sq (μ : ∀ i, X i → ℝ) (w : R → ℝ)
    (F : ∀ i, X i → R → ℝ) :
    (∑ x, productWeight μ x * (tensorKernel w F x) ^ 2) =
      ∑ r, ∑ s, w r * w s * ∏ i, weightedGram (μ i) (F i) r s := by
  classical
  change (∑ x, productWeight μ x *
    (weightedKernel w (fun x r ↦ ∏ i, F i (x i) r) x) ^ 2) = _
  rw [weightedKernel_sq]
  simp only [tensorGram_factor]

end Tensor

end

end PrimeLattice
