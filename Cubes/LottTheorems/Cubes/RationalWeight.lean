import LottTheorems.Cubes.Construction
import LottTheorems.Cubes.UnrestrictedMixed
import LottTheorems.Cubes.RationalBound

/-! # The rational lower bound for the actual retained weight

Fan, Lott, Magyar, Matolcsi and Ruzsa, arXiv:2611.05267v2, Proposition 3.4.
The common-period divisor identity expresses the rational factor of §4 as
the sum of the mixed means from §3. Terms outside the completed modulus
vanish. Every retained divisor of that modulus lies below the cubic cutoff.
-/

namespace LottTheorems.Cubes
open Finset
noncomputable section

/-- The equality between the retained-set formula for the arithmetic factor
and its truncated divisor expression in the proof of Proposition 3.4. -/
theorem rationalFactor_eq_truncated {q : ℕ} [NeZero q] (a : ZMod q)
    {R : ℝ} (hR : 1 ≤ R) :
    rationalFactor R a = ∑ d ∈ (completionModulus q).divisors with R⁻¹ ≤ coefficient d,
      coefficient d * (rationalMixedMean a d).re := by
  classical
  let D := completionModulus q
  let S := D.divisors.filter (fun d ↦ R⁻¹ ≤ coefficient d)
  have hD : D ∣ q := completionModulus_dvd (NeZero.ne q)
  have hD0 : D ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) hD
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hS : S ⊆ retainedDivisors R := by
    intro d hd
    obtain ⟨hdiv, hcut⟩ := Finset.mem_filter.mp hd
    have hpos := Nat.pos_of_mem_divisors hdiv
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, ?_⟩, hcut⟩
    exact (Nat.le_floor_iff (pow_nonneg hR0 3)).mpr (coefficient_support hpos.ne' hR hcut)
  let f (d : ℕ) := coefficient d * (unrestrictedMixedMean a d).re
  calc
    rationalFactor R a = ∑ d ∈ retainedDivisors R, f d := by
      unfold rationalFactor
      apply Finset.sum_congr rfl
      intro d hd
      have h := ramanujanCubicMean_lcm_eq_divisor_sum a (retainedDivisors_ne_zero R hd)
      change _ = coefficient d * (unrestrictedMixedMean a d).re
      rw [unrestrictedMixedMean, h]
      simp only [Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        zero_mul, sub_zero]
    _ = ∑ d ∈ S, f d := by
      symm
      apply Finset.sum_subset hS
      intro d hd hn
      have hb : ¬ d ∣ D := fun h ↦ hn (Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨h, hD0⟩, (Finset.mem_filter.mp hd).2⟩)
      simp [f, unrestrictedMixedMean_eq_zero_of_not_dvd a (retainedDivisors_ne_zero R hd) hb]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdD := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      change coefficient d * (unrestrictedMixedMean a d).re = _
      rw [unrestrictedMixedMean_eq_rationalMixedMean a (hdD.trans hD)]

/-- Proposition 3.4 for the arithmetic factor used on the major arcs.
The constant is uniform in R, q and the primitive numerator a. -/
theorem rationalFactor_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ R : ℝ, 1 ≤ R → -(R⁻¹*C*(q : ℝ)^ε) ≤ rationalFactor R a := by
  obtain ⟨C, hC, h⟩ := truncated_rational_sum_lower_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro q _ a ha R hR
  rw [rationalFactor_eq_truncated a hR]
  exact h q a ha R hR

end
end LottTheorems.Cubes
