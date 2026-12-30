import SimplexDensity.Trace
import SimplexDensity.Spectral
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace expansion and the rectangular moment

This file connects ordinary matrix powers to finite cycle sums, and the
rectangular kernel to the integer counts established in `Trace.lean`.
-/

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
open MeasureTheory

namespace SimplexDensity.Trace

theorem sum_fin_cons {A : Type*} [Fintype A] {n : ℕ}
    (F : (Fin (n + 1) → A) → ℂ) :
    (∑ p : Fin (n + 1) → A, F p) = ∑ a : A, ∑ q : Fin n → A, F (Fin.cons a q) := by
  simpa [Fintype.sum_prod_type, Fin.consEquiv] using
    ((Fin.consEquiv (fun _ : Fin (n + 1) => A)).sum_comp F).symm

def pathProduct {A : Type*} (M : Matrix A A ℂ) (n : ℕ)
    (i j : A) (p : Fin n → A) : ℂ :=
  let q : Fin (n + 1) → A := Fin.cons i p
  (∏ h : Fin n, M (q h.castSucc) (q h.succ)) * M (q (Fin.last n)) j

theorem pathProduct_cons {A : Type*} (M : Matrix A A ℂ) (n : ℕ)
    (i j a : A) (p : Fin n → A) :
    pathProduct M (n + 1) i j (Fin.cons a p) = M i a * pathProduct M n a j p := by
  simp only [pathProduct, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero,
    Fin.cons_succ, Fin.castSucc_succ, Fin.cons_last]
  ring

/-- Every matrix-power entry is a sum over its intermediate vertices. -/
theorem pow_entry_eq_path_sum {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℂ) (n : ℕ) (i j : A) :
    (M ^ (n + 1)) i j = ∑ p : Fin n → A, pathProduct M n i j p := by
  induction n generalizing i j with
  | zero => simp [pathProduct]
  | succ n ih =>
      rw [pow_succ', Matrix.mul_apply, sum_fin_cons]
      simp_rw [ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro p hp
      exact (pathProduct_cons M n i j a p).symm

def cycleProduct {A : Type*} {n : ℕ} (M : Matrix A A ℂ) (p : Fin (n + 1) → A) : ℂ :=
  (∏ h : Fin n, M (p h.castSucc) (p h.succ)) * M (p (Fin.last n)) (p 0)

/-- The cyclic trace expansion, with no spectral assumptions on the matrix. -/
theorem trace_pow_eq_cycle_sum {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℂ) (n : ℕ) :
    Matrix.trace (M ^ (n + 1)) = ∑ p : Fin (n + 1) → A, cycleProduct M p := by
  simp only [Matrix.trace, Matrix.diag_apply, pow_entry_eq_path_sum]
  rw [sum_fin_cons]
  rfl

/-- Successor around the closed trace cycle. -/
def cycleNext {n : ℕ} (h : Fin (n + 1)) : Fin (n + 1) :=
  Fin.lastCases 0 (fun i => i.succ) h

@[simp] theorem cycleNext_last (n : ℕ) : cycleNext (Fin.last n) = 0 := by
  simp [cycleNext]

@[simp] theorem cycleNext_castSucc {n : ℕ} (h : Fin n) : cycleNext h.castSucc = h.succ := by
  simp [cycleNext]

theorem cycleProduct_eq_prod {A : Type*} {n : ℕ} (M : Matrix A A ℂ)
    (p : Fin (n + 1) → A) :
    cycleProduct M p = ∏ h : Fin (n + 1), M (p h) (p (cycleNext h)) := by
  rw [Fin.prod_univ_castSucc]
  simp only [cycleNext_castSucc, cycleNext_last, cycleProduct]

/-- Fourier characters turn sums of integer frequency vectors into products. -/
theorem mFourier_sum {I E : Type*} [Fintype E] (s : Finset I)
    (f : I → E → ℤ) (θ : UnitAddTorus E) :
    UnitAddTorus.mFourier (∑ i ∈ s, f i) θ =
      ∏ i ∈ s, UnitAddTorus.mFourier (f i) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [UnitAddTorus.mFourier_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, UnitAddTorus.mFourier_add, ih]

def edgeFrequency {R s t n : ℕ} (a : Fin (n + 1) → Fin s → Fin R)
    (b : Fin (n + 1) → Fin t → Fin R) (h : Fin (n + 1)) : Fin s × Fin t → ℤ :=
  fun p => (coordinate (a h p.1) - coordinate (a (cycleNext h) p.1)) * coordinate (b h p.2)

theorem traceFrequency_eq_sum {R s t n : ℕ}
    (a : Fin (n + 1) → Fin s → Fin R) (b : Fin (n + 1) → Fin t → Fin R) :
    traceFrequency (a, b) = ∑ h : Fin (n + 1), edgeFrequency a b h := by
  funext p
  rw [Finset.sum_apply, Fin.sum_univ_castSucc]
  simp only [traceFrequency, cyclicConstraint, integerS, integerT, edgeFrequency,
    cycleNext_castSucc, cycleNext_last]

/-- Expand the sums in each Gram entry of one trace cycle. -/
theorem cycleProduct_gram_eq_sum (R s t n : ℕ) (θ : UnitAddTorus (Fin s × Fin t))
    (a : Fin (n + 1) → Fin s → Fin R) :
    cycleProduct
        (rectangularKernel R s t θ * (rectangularKernel R s t θ).conjTranspose) a =
      ∑ b : Fin (n + 1) → Fin t → Fin R,
        UnitAddTorus.mFourier (traceFrequency (a, b)) θ := by
  classical
  rw [cycleProduct_eq_prod]
  simp_rw [gram_entry]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [traceFrequency_eq_sum, mFourier_sum]
  rfl

/-- The expanded character sum is exactly the trace of the actual Gram-matrix power. -/
theorem trace_gram_pow_eq_characterSum (R s t n : ℕ) (θ : UnitAddTorus (Fin s × Fin t)) :
    Matrix.trace
        ((rectangularKernel R s t θ * (rectangularKernel R s t θ).conjTranspose) ^ (n + 1)) =
      traceCharacterSum R s t n θ := by
  classical
  rw [trace_pow_eq_cycle_sum]
  simp_rw [cycleProduct_gram_eq_sum]
  simp only [traceCharacterSum, Fintype.sum_prod_type]

/-- Integrating the actual trace gives exactly the number of integer solutions. -/
theorem integral_trace_gram_pow (R s t n : ℕ) :
    (∫ θ : UnitAddTorus (Fin s × Fin t), Matrix.trace
      ((rectangularKernel R s t θ * (rectangularKernel R s t θ).conjTranspose) ^ (n + 1))
      ∂SimplexDensity.torusMeasure (Fin s × Fin t)) = (traceSolutionCount R s t n : ℂ) := by
  simp_rw [trace_gram_pow_eq_characterSum]
  exact integral_traceCharacterSum R s t n

theorem continuous_rectangularKernel (R s t : ℕ) :
    Continuous (rectangularKernel R s t) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  exact (UnitAddTorus.mFourier _).continuous

theorem continuous_traceCharacterSum (R s t n : ℕ) :
    Continuous (traceCharacterSum R s t n) := by
  unfold traceCharacterSum
  exact continuous_finsetSum _ (fun z _ => (UnitAddTorus.mFourier _).continuous)

/-- The unnormalized rectangular moment is bounded by the exact integer count. -/
theorem integral_norm_pow_le_traceSolutionCount (R s t n : ℕ) :
    (∫ θ : UnitAddTorus (Fin s × Fin t),
      ‖SimplexDensity.kernelOperator (rectangularKernel R s t θ)‖ ^ (2 * (n + 1))
      ∂SimplexDensity.torusMeasure (Fin s × Fin t)) ≤ (traceSolutionCount R s t n : ℝ) := by
  let f : UnitAddTorus (Fin s × Fin t) → ℝ := fun θ =>
    ‖SimplexDensity.kernelOperator (rectangularKernel R s t θ)‖ ^ (2 * (n + 1))
  let g : UnitAddTorus (Fin s × Fin t) → ℂ := fun θ => Matrix.trace
    ((rectangularKernel R s t θ * (rectangularKernel R s t θ).conjTranspose) ^ (n + 1))
  have hfc : Continuous f := (continuous_rectangularKernel R s t).norm.pow _
  have hgc : Continuous g := by
    simpa only [g, trace_gram_pow_eq_characterSum] using continuous_traceCharacterSum R s t n
  have hfi := hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := SimplexDensity.torusMeasure (Fin s × Fin t))
  have hgi := hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := SimplexDensity.torusMeasure (Fin s × Fin t))
  have hpoint : ∀ θ, f θ ≤ (g θ).re := fun θ =>
    SimplexDensity.Spectral.kernelOperator_norm_pow_le_trace
      (rectangularKernel R s t θ) (n + 1) (Nat.succ_pos n)
  have hint := integral_mono hfi hgi.re hpoint
  have hgint : (∫ θ, (g θ).re ∂SimplexDensity.torusMeasure (Fin s × Fin t)) =
      (traceSolutionCount R s t n : ℝ) := by
    calc
      _ = (∫ θ, g θ ∂SimplexDensity.torusMeasure (Fin s × Fin t)).re := integral_re hgi
      _ = (traceSolutionCount R s t n : ℝ) := by
        dsimp only [g]
        rw [integral_trace_gram_pow]
        simp
  exact hint.trans_eq hgint

/-- Combining spectral reduction, Fourier orthogonality, and the injective
integer change of variables gives the complete trace-to-matrix-count bound. -/
theorem integral_norm_pow_le_orthogonalPairCount (R s t n : ℕ) :
    (∫ θ : UnitAddTorus (Fin s × Fin t),
      ‖SimplexDensity.kernelOperator (rectangularKernel R s t θ)‖ ^ (2 * (n + 1))
      ∂SimplexDensity.torusMeasure (Fin s × Fin t)) ≤
        (orthogonalPairCount R s t n : ℝ) * (R : ℝ) ^ (s + t) := by
  apply (integral_norm_pow_le_traceSolutionCount R s t n).trans
  exact_mod_cast traceSolutionCount_le R s t n

end SimplexDensity.Trace
