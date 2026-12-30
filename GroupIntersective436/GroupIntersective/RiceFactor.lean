import GroupIntersective.RicePrimeSift
import GroupIntersective.RicePower

/-! # Local factors in the complete-sum bound

The power of p retained in front of the estimate is
2(γ−1) + v_p(k!). Its product is uniformly bounded over the
auxiliary polynomials by (7.1). -/
noncomputable section
open Polynomial Finset Real
open scoped Classical
namespace GroupIntersective.Rice
variable {p k n : ℕ} {a : ℤ} {f : ℤ[X]} {U : ℝ}

def factorExponent (f : ℤ[X]) (p : ℕ) := 2 * (gamma f p - 1) + factOrd p f.natDegree
def coefficient (k : ℕ) := 2 * (k:ℝ) * k
def factor (f : ℤ[X]) (p : ℕ) := coefficient f.natDegree * ((p^factorExponent f p:ℕ):ℝ)

theorem factor_nonneg (f : ℤ[X]) (p : ℕ) : 0 ≤ factor f p := by
  unfold factor coefficient
  positivity

theorem coefficient_one (hk : 2 ≤ k) : 1 ≤ coefficient k := by
  unfold coefficient
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem coefficient_le (hp : p.Prime) (f : ℤ[X]) : coefficient f.natDegree ≤ factor f p := by
  apply le_mul_of_one_le_right (by unfold coefficient; positivity)
  exact_mod_cast one_le_pow₀ hp.one_le

theorem trivial_factor (hp : p.Prime) (hf : 2 ≤ f.natDegree)
    (he : n ≤ factorExponent f p * 2) :
    ‖completeSum f U a (p^n)‖ ≤ factor f p * sqrt ((p^n:ℕ):ℝ) := by
  have hq := pow_pos hp.pos n
  have hs : sqrt ((p^n:ℕ):ℝ) ≤ factor f p := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (coefficient_one hf))
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by exact_mod_cast
      (show p^n ≤ (p^factorExponent f p)^2 by
        rw [← pow_mul]; exact Nat.pow_le_pow_right hp.pos he)⟩
  apply (completeSum_trivial _ _ _ hq).trans
  simpa only [← sq,Real.sq_sqrt (by positivity : 0 ≤ ((p^n:ℕ):ℝ))] using
    mul_le_mul_of_nonneg_right hs (sqrt_nonneg ((p^n:ℕ):ℝ))

theorem sifted_factor (hw : FiniteFieldWeil) (hp : p.Prime) (hu : (p:ℝ) ≤ U)
    (hf : 2 ≤ f.natDegree) (hn : 0 < n) (ha : IsCoprime a ((p^n:ℕ):ℤ)) :
    ‖completeSum f U a (p^n)‖ ≤ factor f p * sqrt ((p^n:ℕ):ℝ) := by
  by_cases hlarge : 2*gamma f p ≤ n
  · rw [sifted_zero hp hu hlarge ha,norm_zero]
    exact mul_nonneg (factor_nonneg _ _) (sqrt_nonneg _)
  have hpos := gamma_pos f p
  by_cases hg : gamma f p = 1
  · have he : n = 1 := by omega
    by_cases hk : f.natDegree < p
    · rw [he,pow_one] at ha ⊢
      apply (sifted_prime hw hp hu hf hg hk ha).trans
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      apply le_trans _ (coefficient_le hp _)
      exact le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast (show 1 ≤ f.natDegree by omega))
    · have h := factOrd_pos hp (le_of_not_gt hk)
      apply trivial_factor hp hf
      unfold factorExponent
      omega
  · apply trivial_factor hp hf
    unfold factorExponent
    omega

theorem ordinary_factor (hw : FiniteFieldWeil) (hp : p.Prime) (hu : U < (p:ℝ))
    (hf : 2 ≤ f.natDegree) (ha : IsCoprime a ((p^n:ℕ):ℤ)) :
    ‖completeSum f U a (p^n)‖ ≤ factor f p * ((p^n:ℕ):ℝ)^(1 - 1/(f.natDegree:ℝ)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨t,g,ht,hd,hg⟩ := initial_derivative hf hp
  have hr := derivative_degree_bound hp hf le_rfl hd
  have he : t+factOrd p f.natDegree ≤ factorExponent f p := by unfold factorExponent; omega
  rw [unrestricted hp hu]
  apply (power_bound hw hp hf le_rfl hd hg ha n (by omega)).trans
  apply (mul_le_mul (show ((max 1 (red p g).natDegree:ℕ):ℝ) ≤ f.natDegree by
    exact_mod_cast (show max 1 (red p g).natDegree ≤ f.natDegree by omega))
    (cost_bound hp hf n t) (cost_nonneg _ _ _ _) (Nat.cast_nonneg _)).trans
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul (by unfold coefficient; nlinarith [sq_nonneg (f.natDegree:ℝ)])
    (by exact_mod_cast Nat.pow_le_pow_right hp.pos he) (by positivity)
    (by unfold coefficient; positivity)

theorem general_factor (hw : FiniteFieldWeil) (hp : p.Prime)
    (hf : 2 ≤ f.natDegree) (hn : 0 < n) (ha : IsCoprime a ((p^n:ℕ):ℤ)) :
    ‖completeSum f U a (p^n)‖ ≤ factor f p * ((p^n:ℕ):ℝ)^(1 - 1/(f.natDegree:ℝ)) := by
  rcases le_or_gt (p:ℝ) U with hu|hu
  · apply (sifted_factor hw hp hu hf hn ha).trans
    apply mul_le_mul_of_nonneg_left _ (factor_nonneg _ _)
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_pow₀ hp.one_le)
    have h : (2:ℝ) ≤ f.natDegree := by exact_mod_cast hf
    linarith [one_div_le_one_div_of_le (show (0:ℝ) < 2 by norm_num) h]
  · exact ordinary_factor hw hp hu hf ha

end GroupIntersective.Rice
