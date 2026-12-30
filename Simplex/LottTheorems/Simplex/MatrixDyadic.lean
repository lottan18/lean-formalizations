import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Dyadic summation for integer matrix orthogonality
Lott–Magyar–Ponagandla, arXiv:2609.13126v4, Appendix B, proof of Lemma
B.1. The two dyadic exponents are positive since the column number is
strictly larger than the sum of the two row counts.
-/
namespace LottTheorems.Simplex
open Finset

/-- Since the dyadic ratio is at least two, each finite series is bounded
by twice its largest term, uniformly in the endpoint. -/
theorem dyadic_series_le (p J : ℕ) (hp : 0 < p) :
    (∑ j ∈ range (J+1), (2:ℝ)^(j*p)) ≤ 2*(2:ℝ)^(J*p) := by
  have hr : (2:ℝ) ≤ 2^p := by
    simpa using (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (show 1 ≤ p from hp))
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ]
    have hlast : (2:ℝ)*(2:ℝ)^(J*p) ≤ (2:ℝ)^((J+1)*p) := by
      rw [Nat.succ_mul, pow_add, mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    linarith only [ih, hlast]

/-- The determinant-height rectangle costs at most four times its top term. -/
theorem dyadic_rectangle_le (p q J L : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑ j ∈ range (J+1), ∑ l ∈ range (L+1), (2:ℝ)^(j*p)*(2:ℝ)^(l*q)) ≤
      4*(2:ℝ)^(J*p)*(2:ℝ)^(L*q) := by
  rw [← sum_mul_sum]
  calc
    _ ≤ (2*(2:ℝ)^(J*p)) * (2*(2:ℝ)^(L*q)) :=
      mul_le_mul (dyadic_series_le _ _ hp) (dyadic_series_le _ _ hq) (by positivity) (by positivity)
    _ = _ := by ring

/-- The rank contribution exponent grows up to the largest permitted row ranks. -/
theorem matrix_rank_exponent_le {n s t a b : ℕ} (ha : a ≤ s) (hb : b ≤ t)
    (hs : 2*s ≤ n) (ht : 2*t ≤ n) :
    a*(n-b)+b*(n-a) ≤ n*(s+t)-2*s*t := by
  have han : a ≤ n := by omega
  have hbn : b ≤ n := by omega
  apply Nat.le_sub_of_add_le
  zify [han,hbn]
  have hsa : (a:ℤ) ≤ s := by exact_mod_cast ha
  have htb : (b:ℤ) ≤ t := by exact_mod_cast hb
  have hns : 2*(s:ℤ) ≤ n := by exact_mod_cast hs
  have hnb : 2*(b:ℤ) ≤ n := by exact_mod_cast (show 2*b ≤ n by omega)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hsa) (sub_nonneg.mpr hnb),
    mul_nonneg (sub_nonneg.mpr htb) (sub_nonneg.mpr hns)]

/-- After the fixed-lattice multiplicity and flag estimates, a rank block
has the power stated in B.1. The coarse determinant cutoffs A,B are left
explicit so constants from Hadamard's bound can be retained. -/
theorem matrix_dyadic_rank_bound {n s t a b J L : ℕ} {R A B : ℝ}
    (hR : 1 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a ≤ s) (hb : b ≤ t) (hs : 2*s ≤ n) (ht : 2*t ≤ n) (hst : s+t < n)
    (hJ : (2:ℝ)^J ≤ A*R^a) (hL : (2:ℝ)^L ≤ B*R^b) :
    R^(a*s+b*t) * (∑ j ∈ range (J+1), ∑ l ∈ range (L+1),
        (2:ℝ)^(j*(n-b-s))*(2:ℝ)^(l*(n-a-t))) ≤
      4*A^(n-b-s)*B^(n-a-t)*R^(n*(s+t)-2*s*t) := by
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
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR (matrix_rank_exponent_le ha hb hs ht)) (by positivity)

end LottTheorems.Simplex
