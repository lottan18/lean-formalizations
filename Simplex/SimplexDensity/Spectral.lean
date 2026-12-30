import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic
import SimplexDensity.Cut

/-!
# Spectral reduction of rectangular operator moments

All matrix norms in this file are Euclidean operator norms.  Positive
semidefinite matrices have nonnegative eigenvalues, so a power of their
largest eigenvalue is bounded by the sum of those powers.
-/

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace SimplexDensity.Spectral

theorem trace_pow_eq_sum_eigenvalues_pow {A : Type*} [Fintype A] [DecidableEq A]
    {M : Matrix A A ℂ} (hM : M.IsHermitian) (p : ℕ) :
    Matrix.trace (M ^ p) = ∑ i : A, (hM.eigenvalues i : ℂ) ^ p := by
  calc
    Matrix.trace (M ^ p) = Matrix.trace
        (Unitary.conjStarAlgAut ℂ _ hM.eigenvectorUnitary
          ((Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))) ^ p)) := by
      rw [map_pow]
      exact congrArg (fun Q : Matrix A A ℂ => Matrix.trace (Q ^ p)) hM.spectral_theorem
    _ = Matrix.trace ((Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))) ^ p) := by
      simp [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
    _ = ∑ i : A, (hM.eigenvalues i : ℂ) ^ p := by
      rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
      rfl

theorem norm_eq_eigenvalue_norm {A : Type*} [Fintype A] [DecidableEq A]
    {M : Matrix A A ℂ} (hM : M.IsHermitian) :
    ‖M‖ = ‖fun i : A => (hM.eigenvalues i : ℂ)‖ := by
  conv_lhs => rw [hM.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  rfl

/-- The maximum-eigenvalue estimate underlying the trace reduction. -/
theorem norm_pow_le_trace_pow {A : Type*} [Fintype A] [DecidableEq A]
    {M : Matrix A A ℂ} (hM : M.PosSemidef) (p : ℕ) (hp : 0 < p) :
    ‖M‖ ^ p ≤ (Matrix.trace (M ^ p)).re := by
  have ht : (Matrix.trace (M ^ p)).re = ∑ i : A, hM.isHermitian.eigenvalues i ^ p := by
    rw [trace_pow_eq_sum_eigenvalues_pow hM.isHermitian]
    simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [ht]
  cases isEmpty_or_nonempty A with
  | inl he =>
      let := he
      have hzero : M = 0 := Subsingleton.elim _ _
      simp [hzero, hp.ne']
  | inr hn =>
      let := hn
      obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ
        hM.isHermitian.eigenvalues Finset.univ_nonempty
      have hnorm : ‖M‖ ≤ hM.isHermitian.eigenvalues i := by
        rw [norm_eq_eigenvalue_norm hM.isHermitian]
        apply (pi_norm_le_iff_of_nonneg (hM.eigenvalues_nonneg i)).mpr
        intro j
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hM.eigenvalues_nonneg j)]
        exact hmax j (Finset.mem_univ j)
      calc
        ‖M‖ ^ p ≤ hM.isHermitian.eigenvalues i ^ p :=
          pow_le_pow_left₀ (norm_nonneg M) hnorm p
        _ ≤ ∑ j : A, hM.isHermitian.eigenvalues j ^ p :=
          Finset.single_le_sum (fun j _ => pow_nonneg (hM.eigenvalues_nonneg j) p) hi

/-- The rectangular matrix norm to trace-power inequality. -/
theorem rectangular_norm_pow_le_trace {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (K : Matrix A B ℂ) (p : ℕ) (hp : 0 < p) :
    ‖K‖ ^ (2 * p) ≤ (Matrix.trace ((K * K.conjTranspose) ^ p)).re := by
  have hgram : ‖K * K.conjTranspose‖ = ‖K‖ * ‖K‖ := by
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] using
      Matrix.l2_opNorm_conjTranspose_mul_self K.conjTranspose
  calc
    ‖K‖ ^ (2 * p) = ‖K * K.conjTranspose‖ ^ p := by rw [hgram, pow_mul, pow_two]
    _ ≤ (Matrix.trace ((K * K.conjTranspose) ^ p)).re :=
      norm_pow_le_trace_pow (Matrix.posSemidef_self_mul_conjTranspose K) p hp

/-- The same inequality for the finite-kernel continuous linear operator. -/
theorem kernelOperator_norm_pow_le_trace {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (K : Matrix A B ℂ) (p : ℕ) (hp : 0 < p) :
    ‖SimplexDensity.kernelOperator K‖ ^ (2 * p) ≤
      (Matrix.trace ((K * Matrix.conjTranspose K) ^ p)).re := by
  exact rectangular_norm_pow_le_trace K p hp

end SimplexDensity.Spectral
