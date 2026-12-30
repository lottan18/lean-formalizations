import LottTheorems.Cubes.MajorRational
import LottTheorems.Cubes.Ramanujan
import LottTheorems.Cubes.CRT
import LottTheorems.Cubes.LocalPositivity
import LottTheorems.Cubes.DivisorIndex
import LottTheorems.Cubes.Truncation

/-! # The completed rational sum
The first identity in (29) uses precisely the divisors of the completed
modulus. The last inequality is a product of the primitive local witnesses.
-/
namespace LottTheorems.Cubes
noncomputable section

def completionModulus (q : ℕ) : ℕ :=
  primeExponentProduct q (fun p => (q.factorization p.val+2)/3)

theorem completionModulus_dvd {q : ℕ} (hq : q ≠ 0) : completionModulus q ∣ q := by
  calc
    completionModulus q ∣ ∏ p : q.primeFactors, p.val ^ (q.factorization p.val) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow _ (by
        change (q.factorization p.val + 2) / 3 ≤ q.factorization p.val
        omega)
    _ = q := (Nat.prod_primeFactors_coe_pow_factorization hq).symm

theorem completed_eq_divisor_sum {q : ℕ} [NeZero q] (a : ZMod q) :
    completedCubicMean a = ∑ d ∈ (completionModulus q).divisors,
      (coefficient d : ℂ) * rationalMixedMean a d := by
  classical
  let K (p : q.primeFactors) := (q.factorization p.val+2)/3
  let F (d : ℕ) := (coefficient d : ℂ) * rationalMixedMean a d
  rw [completedCubicMean_eq_sum_mixed]
  change _ = ∑ d ∈ (primeExponentProduct q K).divisors, F d
  rw [← sum_exponents_eq_divisors q K F]
  apply Finset.sum_congr rfl
  intro k _
  let v (p : q.primeFactors) := (k p).val
  have hb := primeExponentProduct_factors q v primePowerCoefficient (fun _ => rfl)
  have hr (n : ℕ) := primeExponentProduct_factors q v
    (fun p k => primePowerRamanujan p n k) (fun _ => rfl)
  change _ = (coefficient (primeExponentProduct q v) : ℂ) * rationalMixedMean a (primeExponentProduct q v)
  unfold coefficient rationalMixedMean ramanujanProduct
  rw [hb, Complex.ofReal_prod]
  congr 1
  apply congrArg (completeCubicMean a)
  funext x
  rw [hr, Complex.ofReal_prod]

/-- Nonnegativity of the full sum in (29). All local positivity hypotheses
are discharged using Lemmas 3.1 and 3.2. -/
theorem completed_divisor_sum_nonneg {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    0 ≤ ∑ d ∈ (completionModulus q).divisors, coefficient d * (rationalMixedMean a d).re := by
  obtain ⟨t, ht, he⟩ := completedCubicMean_nonneg_of_local a ha (by
    intro p b hb
    letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    let z := localCubicMean p.val (q.factorization p.val) b
    obtain ⟨him, hre⟩ := localCubicMean_nonneg p.val hb (q.factorization p.val)
    refine ⟨z.re, hre, ?_⟩
    change z = (z.re : ℂ)
    apply Complex.ext <;> simp [z, him])
  rw [completed_eq_divisor_sum] at he
  have h := congrArg Complex.re he
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [h]
  exact ht

end
end LottTheorems.Cubes
