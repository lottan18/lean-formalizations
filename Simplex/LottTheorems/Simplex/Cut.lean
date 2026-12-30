import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-! The finite-dimensional cut-operator reduction of §6, with counting measure.
Weights can be incorporated by multiplying each input by the square root of its mass. -/

noncomputable section
open scoped Classical
open scoped ComplexConjugate
open Finset Fintype WithLp

namespace LottTheorems.Simplex

/-- The counting-measure ℓ² norm. -/
def cutL2 {X : Type*} [Fintype X] (f : X → ℂ) : ℝ :=
  ‖toLp 2 f‖

theorem cutL2_sq {X : Type*} [Fintype X] (f : X → ℂ) :
    cutL2 f ^ 2 = ∑ x, ‖f x‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (toLp 2 f)

theorem cutL2_nonneg {X : Type*} [Fintype X] (f : X → ℂ) : 0 ≤ cutL2 f :=
  norm_nonneg _

/-- The ℓ² operator norm of a rectangular kernel, with counting measure on both sides. -/
def cutOpNorm {X Y : Type*} [Fintype X] [Fintype Y] (K : Matrix X Y ℂ) : ℝ := by
  classical
  exact ‖(Matrix.toEuclideanLin K).toContinuousLinearMap‖

theorem cutOpNorm_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (K : Matrix X Y ℂ) :
    0 ≤ cutOpNorm K := norm_nonneg _

theorem cutL2_mulVec_le {X Y : Type*} [Fintype X] [Fintype Y]
    (K : Matrix X Y ℂ) (f : Y → ℂ) :
    cutL2 (K.mulVec f) ≤ cutOpNorm K * cutL2 f := by
  classical
  exact (Matrix.toEuclideanLin K).toContinuousLinearMap.le_opNorm (toLp 2 f)

theorem cutOpNorm_le {X Y : Type*} [Fintype X] [Fintype Y] (K : Matrix X Y ℂ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ f, cutL2 (K.mulVec f) ≤ C * cutL2 f) : cutOpNorm K ≤ C := by
  classical
  exact ContinuousLinearMap.opNorm_le_bound _ hC (fun f => h (ofLp f))

theorem cutL2_phase {X : Type*} [Fintype X] (u f : X → ℂ) (hu : ∀ x, ‖u x‖ = 1) :
    cutL2 (fun x => u x * f x) = cutL2 f := by
  apply (sq_eq_sq₀ (cutL2_nonneg _) (cutL2_nonneg _)).mp
  simp [cutL2_sq, hu]

theorem cutL2_prod {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (f : ∀ i, X i → ℂ) :
    cutL2 (fun x : ∀ i, X i => ∏ i, f i (x i)) = ∏ i, cutL2 (f i) := by
  classical
  apply (sq_eq_sq₀ (cutL2_nonneg _) (prod_nonneg (fun i _ => cutL2_nonneg _))).mp
  simp only [cutL2_sq, norm_prod, ← Finset.prod_pow, Fintype.prod_sum]

/-- Lemma 6.1 for two groups of finite coordinates. The kernel may be any complex
matrix. Multiplication by either one-sided phase preserves the input norm. -/
theorem cut_reduction {X Y : Type*} [Fintype X] [Fintype Y] (K : Matrix X Y ℂ)
    (u f : X → ℂ) (v g : Y → ℂ) (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ y, ‖v y‖ = 1) :
    ‖∑ x, (u x * f x) * ∑ y, K x y * (v y * g y)‖ ≤
      cutOpNorm K * cutL2 f * cutL2 g := by
  let a : EuclideanSpace ℂ X := toLp 2 (fun x => conj (u x * f x))
  let b : EuclideanSpace ℂ X := toLp 2 (K.mulVec (fun y => v y * g y))
  have he : inner ℂ a b = ∑ x, (u x * f x) * ∑ y, K x y * (v y * g y) := by
    simp [a, b, PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct, mul_comm]
  have ha : ‖a‖ = cutL2 f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (cutL2_nonneg _)).mp
    simp [a, EuclideanSpace.norm_sq_eq, cutL2_sq, hu]
  have hb : ‖b‖ ≤ cutOpNorm K * cutL2 g := by
    change cutL2 (K.mulVec (fun y => v y * g y)) ≤ _
    simpa only [cutL2_phase v g hv] using cutL2_mulVec_le K (fun y => v y * g y)
  rw [← he]
  calc
    ‖inner ℂ a b‖ ≤ ‖a‖ * ‖b‖ := norm_inner_le_norm _ _
    _ ≤ cutL2 f * (cutOpNorm K * cutL2 g) := by
      rw [ha]
      exact mul_le_mul_of_nonneg_left hb (cutL2_nonneg _)
    _ = _ := by ring

/-- The product of the individual input norms in the cut reduction. Both
sides of the partition may have distinct vertex spaces. -/
theorem cut_reduction_product {S T : Type*} [Fintype S] [Fintype T]
    {X : S → Type*} {Y : T → Type*} [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
    (K : Matrix (∀ i, X i) (∀ j, Y j) ℂ)
    (u : (∀ i, X i) → ℂ) (v : (∀ j, Y j) → ℂ)
    (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ y, ‖v y‖ = 1)
    (f : ∀ i, X i → ℂ) (g : ∀ j, Y j → ℂ) :
    ‖∑ x, (u x * ∏ i, f i (x i)) * ∑ y, K x y * (v y * ∏ j, g j (y j))‖ ≤
      cutOpNorm K * (∏ i, cutL2 (f i)) * ∏ j, cutL2 (g j) := by
  simpa only [cutL2_prod] using cut_reduction K u (fun x => ∏ i, f i (x i))
    v (fun y => ∏ j, g j (y j)) hu hv

end LottTheorems.Simplex
