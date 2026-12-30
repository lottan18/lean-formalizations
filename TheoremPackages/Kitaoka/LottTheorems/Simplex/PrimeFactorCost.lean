import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Absorbing the prime factor cost in Lemma 8.5 -/

namespace LottTheorems.Simplex

/-- A constant for each distinct prime factor can be absorbed into any
positive real power of the modulus. -/
theorem primeFactorCost_bound (C η : ℝ) (hC : 1 ≤ C) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, q ≠ 0 → C ^ q.primeFactors.card ≤ D * (q : ℝ)^η := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨M,hM⟩ := exists_nat_gt (C ^ η⁻¹)
  refine ⟨C^M,pow_pos hC0 _,?_⟩
  intro q hq
  let S := q.primeFactors.filter (· < M)
  have hSM : S.card ≤ M := by
    have hs : S ⊆ Finset.range M := fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hs
  have hsmall : (∏ p ∈ q.primeFactors, if p < M then C else 1) ≤ C^M := by
    rw [Finset.prod_ite (fun _ => C) (fun _ => (1:ℝ))]
    simpa [S] using pow_le_pow_right₀ hC hSM
  have hlarge : (∏ p ∈ q.primeFactors, (p:ℝ)^η) ≤ (q:ℝ)^η := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _]
    have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q)
    apply Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _ hη.le
    simpa only [Nat.cast_prod] using (Nat.cast_le.mpr h : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≤ q)
  calc
    _ = ∏ _p ∈ q.primeFactors, C := by simp
    _ ≤ ∏ p ∈ q.primeFactors, ((if p < M then C else 1) * (p:ℝ)^η) := by
      apply Finset.prod_le_prod (fun _ _ => hC0.le)
      intro p hp
      split_ifs with h
      · exact le_mul_of_one_le_right hC0.le (Real.one_le_rpow (by exact_mod_cast
            (Nat.prime_of_mem_primeFactors hp).one_le) hη.le)
      · rw [one_mul]
        have hMp : (M:ℝ) ≤ p := by exact_mod_cast le_of_not_gt h
        simpa [Real.rpow_inv_rpow hC0.le hη.ne'] using
          Real.rpow_le_rpow (Real.rpow_nonneg hC0.le _) (hM.le.trans hMp) hη.le
    _ = _ := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul hsmall hlarge (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg hC0.le _)


open scoped ENNReal in
/-- Combine the local exponent −1−2η at every prime power and absorb the
factor for each distinct prime to obtain the global exponent −1−η. -/
theorem primePower_product_decay (C η : ℝ) (hC : 1 ≤ C) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) (_hq : q ≠ 0) (w : q.primeFactors → ℝ≥0∞),
      (∀ p, w p ≤ ENNReal.ofReal C * ((p.val ^ q.factorization p.val : ℕ) : ℝ≥0∞)^(-(1+2*η))) →
      ∏ p, w p ≤ ENNReal.ofReal D * (q : ℝ≥0∞)^(-(1+η)) := by
  obtain ⟨D,hD,hcost⟩ := primeFactorCost_bound C η hC hη
  refine ⟨D,hD,?_⟩
  intro q hq w hw
  have hp : (∏ p : q.primeFactors, ((p.val^q.factorization p.val : ℕ) : ℝ≥0∞)) = q := by
    exact_mod_cast (Nat.prod_primeFactors_coe_pow_factorization hq).symm
  have hcost' := ENNReal.ofReal_le_ofReal (hcost q hq)
  rw [ENNReal.ofReal_pow (zero_le_one.trans hC), ENNReal.ofReal_mul hD.le,
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg q) hη.le, ENNReal.ofReal_natCast] at hcost'
  have hq0 : (q:ℝ≥0∞) ≠ 0 := by exact_mod_cast hq
  calc
    _ ≤ ∏ p : q.primeFactors, ENNReal.ofReal C * ((p.val^q.factorization p.val : ℕ) : ℝ≥0∞)^(-(1+2*η)) :=
      Finset.prod_le_prod' fun p _ => hw p
    _ = ENNReal.ofReal C ^ q.primeFactors.card * (q:ℝ≥0∞)^(-(1+2*η)) := by
      rw [Finset.prod_mul_distrib, ENNReal.prod_rpow_of_ne_top (f := fun p : q.primeFactors => ((p.val^q.factorization p.val : ℕ) : ℝ≥0∞)) (fun _ _ => ENNReal.natCast_ne_top _), hp]
      simp
    _ ≤ (ENNReal.ofReal D * (q:ℝ≥0∞)^η) * (q:ℝ≥0∞)^(-(1+2*η)) :=
      mul_le_mul_left hcost' _
    _ = _ := by
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hq0 (ENNReal.natCast_ne_top _)]
      congr 2
      ring

end LottTheorems.Simplex
