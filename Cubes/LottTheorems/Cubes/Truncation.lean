import LottTheorems.Cubes.Local
import LottTheorems.Cubes.DivisorBound

/-! # Removing the small coefficients in Proposition 3.4 -/
namespace LottTheorems.Cubes

theorem two_pow_primeFactors_card_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  classical
  rw [Nat.card_divisors hn, ← Finset.prod_const]
  apply Finset.prod_le_prod' (g := fun p => n.factorization p + 1)
  intro p hp
  have h := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- The truncation argument in Proposition 3.4. The inputs on c are (26)
and positivity (29). -/
theorem truncated_sum_lower_bound {D q : ℕ} (hq : q ≠ 0) (hD : D ∣ q)
    (b c : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ d ∈ D.divisors, 0 ≤ b d)
    (hc : ∀ d ∈ D.divisors, |c d| ≤ (2 : ℝ) ^ d.primeFactors.card)
    (hpos : 0 ≤ ∑ d ∈ D.divisors, b d * c d) :
    -(t * (q.divisors.card : ℝ)^2) ≤
      ∑ d ∈ D.divisors with t ≤ b d, b d * c d := by
  classical
  have hD0 : D ≠ 0 := by rintro rfl; exact hq (by simpa using hD)
  have hmono := Finset.card_le_card (Nat.divisors_subset_of_dvd hq hD)
  have hc' (d : ℕ) (hd : d ∈ D.divisors) : c d ≤ (q.divisors.card : ℝ) := by
    have hd0 := Nat.pos_of_mem_divisors hd
    have hcard := Finset.card_le_card (Nat.divisors_subset_of_dvd hD0 (Nat.dvd_of_mem_divisors hd))
    refine (le_abs_self _).trans ((hc d hd).trans ?_)
    exact_mod_cast (two_pow_primeFactors_card_le hd0.ne').trans (hcard.trans hmono)
  let s := D.divisors.filter fun d => ¬t ≤ b d
  have hcount : s.card ≤ q.divisors.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hmono
  have htail : (∑ d ∈ s, b d * c d) ≤ t * (q.divisors.card : ℝ)^2 := by
    calc
      (∑ d ∈ s, b d * c d) ≤ ∑ _d ∈ s, t * (q.divisors.card : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hmem, hsmall⟩ := Finset.mem_filter.mp hd
        exact (mul_le_mul_of_nonneg_left (hc' d hmem) (hb d hmem)).trans
          (mul_le_mul_of_nonneg_right (le_of_not_ge hsmall) (by positivity))
      _ = (s.card : ℝ) * (t * (q.divisors.card : ℝ)) := by simp
      _ ≤ (q.divisors.card : ℝ) * (t * (q.divisors.card : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)
      _ = _ := by ring
  have hsplit := Finset.sum_filter_add_sum_filter_not D.divisors (fun d => t ≤ b d) (fun d => b d * c d)
  change (∑ d ∈ D.divisors with t ≤ b d, b d * c d) + (∑ d ∈ s, b d * c d) = _ at hsplit
  linarith

theorem coefficient_truncation_estimate (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D q : ℕ), q ≠ 0 → D ∣ q → ∀ R : ℝ, 1 ≤ R →
      ∀ c : ℕ → ℝ, (∀ d ∈ D.divisors, |c d| ≤ (2 : ℝ)^d.primeFactors.card) →
      (0 ≤ ∑ d ∈ D.divisors, coefficient d * c d) →
      -(R⁻¹ * C * (q : ℝ)^ε) ≤
        ∑ d ∈ D.divisors with R⁻¹ ≤ coefficient d, coefficient d * c d := by
  obtain ⟨C, hC, hdiv⟩ := divisor_card_sq_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro D q hq hD R hR c hc hpos
  have hRpos : 0 < R := by linarith
  have hb (d : ℕ) (hd : d ∈ D.divisors) : 0 ≤ coefficient d :=
    (coefficient_bounds (Nat.pos_of_mem_divisors hd).ne').1.le
  apply le_trans _ (truncated_sum_lower_bound hq hD coefficient c
    (inv_nonneg.mpr hRpos.le) hb hc hpos)
  apply neg_le_neg
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hdiv q hq) (inv_nonneg.mpr hRpos.le)

end LottTheorems.Cubes
