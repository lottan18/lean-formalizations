import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # The divisor estimate used in Proposition 3.4

For a fixed exponent δ, the primes with p^δ < 2 form a bounded set. Each
such prime costs one constant, uniformly in its exponent in the factorization.
-/

namespace LottTheorems.Cubes

private theorem rpow_prime_factorization (q : ℕ) (hq : q ≠ 0) (δ : ℝ) :
    ∏ p ∈ q.primeFactors, ((p : ℝ) ^ δ) ^ q.factorization p = (q : ℝ) ^ δ := by
  have hp (s : Finset ℕ) :
      ∏ p ∈ s, ((p : ℝ) ^ δ) ^ q.factorization p =
        (∏ p ∈ s, (p : ℝ) ^ q.factorization p) ^ δ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hs ih =>
      rw [Finset.prod_insert hs, Finset.prod_insert hs, ih, Real.mul_rpow (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ by positivity)]
      congr 1
      rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity), mul_comm]
  rw [hp]
  congr 1
  exact_mod_cast (Nat.prod_primeFactors_pow_factorization hq).symm

private theorem divisor_card_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q ≠ 0 → (q.divisors.card : ℝ) ≤ C * (q : ℝ) ^ δ := by
  let B := (2 : ℝ) ^ δ
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) hδ
  let D := max 1 (1 / (B - 1))
  have hD : 1 ≤ D := le_max_left _ _
  have hDB : 1 ≤ D * (B - 1) := (div_le_iff₀ (by linarith)).mp (le_max_right _ _)
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) ^ δ⁻¹)
  refine ⟨D ^ M, pow_pos (by linarith) _, ?_⟩
  intro q hq
  have localBound (p : ℕ) (hp : p.Prime) (k : ℕ) :
      (k : ℝ) + 1 ≤ (if p < M then D else 1) * ((p : ℝ) ^ δ) ^ k := by
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    split_ifs with hsmall
    · have hbern := one_add_mul_sub_le_pow (a := B) (by linarith) k
      have hlocal : (k : ℝ) + 1 ≤ D * B ^ k := by
        calc
          _ ≤ D + k * (D * (B - 1)) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hDB)]
          _ = D * (1 + k * (B - 1)) := by ring
          _ ≤ D * B ^ k := by gcongr
      apply hlocal.trans
      gcongr
      exact Real.rpow_le_rpow (by norm_num) hp₂ hδ.le
    · rw [one_mul]
      have hbase : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have hMp : (M : ℝ) ≤ p := by exact_mod_cast (le_of_not_gt hsmall)
        simpa [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 2) hδ.ne'] using
          Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) (hM.le.trans hMp) hδ.le
      have htwo : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self
      exact htwo.trans (pow_le_pow_left₀ (by norm_num) hbase k)
  let S := q.primeFactors.filter (· < M)
  have hSM : S.card ≤ M := by
    have hs : S ⊆ Finset.range M := fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hs
  have hcost : (∏ p ∈ q.primeFactors, if p < M then D else 1) ≤ D ^ M := by
    rw [Finset.prod_ite (fun _ ↦ D) (fun _ ↦ (1 : ℝ))]
    simpa [S] using pow_le_pow_right₀ hD hSM
  rw [Nat.card_divisors hq, Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, ((if p < M then D else 1) * ((p : ℝ) ^ δ) ^ q.factorization p) := by
      apply Finset.prod_le_prod (fun _ _ ↦ by positivity)
      exact fun p hp ↦ localBound p (Nat.prime_of_mem_primeFactors hp) _
    _ = _ := Finset.prod_mul_distrib
    _ ≤ D ^ M * (q : ℝ) ^ δ := by rw [rpow_prime_factorization q hq δ]; gcongr

/-- For every ε > 0, τ(q)² is bounded by a constant times q^ε uniformly in q ≥ 1. -/
theorem divisor_card_sq_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q ≠ 0 →
      (q.divisors.card : ℝ) ^ 2 ≤ C * (q : ℝ) ^ ε := by
  obtain ⟨D, hD, h⟩ := divisor_card_bound (ε / 2) (by positivity)
  refine ⟨D ^ 2, by positivity, fun q hq ↦ ?_⟩
  calc
    _ ≤ (D * (q : ℝ) ^ (ε / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) (h q hq) _
    _ = D ^ 2 * (q : ℝ) ^ ε := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
      congr 2
      ring

end LottTheorems.Cubes
