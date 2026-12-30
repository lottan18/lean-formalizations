import LottTheorems.Simplex.MatrixRankCount

/-! # Aggregating the primitive-lattice dyadic blocks in Lemma B.1
This reduction starts exactly at the two-height estimate in Appendix B: a
fixed positive-rank contribution is a product of the point-count factor
and a two-dimensional geometric series up to the determinant cutoffs.
-/
namespace LottTheorems.Simplex
open Finset

theorem matrix_dyadic_rank_bound_sharp {n s t a b J L : ℕ} {R A B : ℝ}
    (hR : 1 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a ≤ s) (hb : b ≤ t) (hst : s+t < n)
    (hJ : (2:ℝ)^J ≤ A*R^a) (hL : (2:ℝ)^L ≤ B*R^b) :
    R^(a*s+b*t) * (∑ j ∈ range (J+1), ∑ l ∈ range (L+1),
        (2:ℝ)^(j*(n-b-s))*(2:ℝ)^(l*(n-a-t))) ≤
      4*A^(n-b-s)*B^(n-a-t)*R^(a*(n-b)+b*(n-a)) := by
  have hRp := zero_lt_one.trans_le hR
  have h₁ : 0 < n-b-s := by omega
  have h₂ : 0 < n-a-t := by omega
  have hJ' : (2:ℝ)^(J*(n-b-s)) ≤ (A*R^a)^(n-b-s) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hJ _
  have hL' : (2:ℝ)^(L*(n-a-t)) ≤ (B*R^b)^(n-a-t) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hL _
  have he : a*s+b*t+a*(n-b-s)+b*(n-a-t) = a*(n-b)+b*(n-a) := by
    have h₁' : n-b-s+s = n-b := Nat.sub_add_cancel (by omega)
    have h₂' : n-a-t+t = n-a := Nat.sub_add_cancel (by omega)
    nlinarith only [congrArg (fun m => a*m) h₁',congrArg (fun m => b*m) h₂']
  calc
    _ ≤ R^(a*s+b*t) * (4*2^(J*(n-b-s))*2^(L*(n-a-t))) :=
      mul_le_mul_of_nonneg_left (dyadic_rectangle_le _ _ _ _ h₁ h₂) (by positivity)
    _ ≤ R^(a*s+b*t) * (4*(A*R^a)^(n-b-s)*(B*R^b)^(n-a-t)) := by gcongr
    _ = 4*A^(n-b-s)*B^(n-a-t)*R^(a*(n-b)+b*(n-a)) := by
      simp only [mul_pow, ← pow_mul, ← he, pow_add]
      ring

/-- The conclusion of B.1 from the determinant bounds for its actual
positive-rank blocks. All summations, including the zero-rank cases and
the finite rank partition, are discharged. -/
theorem integer_matrix_orthogonality_of_dyadic_blocks {s t n : ℕ}
    (hs : 2*s ≤ n) (ht : 2*t ≤ n) (hst : s+t < n)
    {A B C : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 0 < C)
    (hblock : ∀ R a b : ℕ, 1 ≤ R → 0 < a → a ≤ s → 0 < b → b ≤ t →
      ∃ J L : ℕ, (2:ℝ)^J ≤ A*(R:ℝ)^a ∧ (2:ℝ)^L ≤ B*(R:ℝ)^b ∧
      ((matrixRankBlock s t n R a b).card : ℝ) ≤ C*((R:ℝ)^(a*s+b*t) *
        (∑ j ∈ range (J+1), ∑ l ∈ range (L+1),
          (2:ℝ)^(j*(n-b-s))*(2:ℝ)^(l*(n-a-t))))) :
    ∃ K > (0:ℝ), ∀ R : ℕ, 1 ≤ R →
      ((orthogonalMatrixPairs s t n R).card : ℝ) ≤ K*(R:ℝ)^(n*(s+t)-2*s*t) := by
  have hAp := zero_lt_one.trans_le hA
  have hBp := zero_lt_one.trans_le hB
  refine integer_matrix_orthogonality_of_rank_blocks hs ht (C := C*(4*A^n*B^n)) (by positivity) ?_
  intro R a b hR ha₀ ha hb₀ hb
  obtain ⟨J,L,hJ,hL,hZ⟩ := hblock R a b hR ha₀ ha hb₀ hb
  have hc := matrix_dyadic_rank_bound_sharp (by exact_mod_cast hR : 1 ≤ (R:ℝ)) hAp.le hBp.le ha hb hst hJ hL
  have hp : A^(n-b-s) ≤ A^n := pow_le_pow_right₀ hA (by omega)
  have hq : B^(n-a-t) ≤ B^n := pow_le_pow_right₀ hB (by omega)
  refine hZ.trans ((mul_le_mul_of_nonneg_left hc hC.le).trans ?_)
  rw [← mul_assoc C _ ((R:ℝ)^_)]
  gcongr

end LottTheorems.Simplex
