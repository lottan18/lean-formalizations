import LottTheorems.Simplex.CutNumerator

/-! # Collecting the cut factors in the prime-power numerator bound (§8.5) -/

namespace LottTheorems.Simplex
noncomputable section
open Finset
open scoped ENNReal

private theorem prod_fixed_base {ι : Type*} (S : Finset ι) (Q : ℝ≥0∞)
    (hQ : Q ≠ 0) (hQ' : Q ≠ ⊤) (a : ι → ℝ) :
    (∏ j ∈ S, Q^(a j)) = Q^(∑ j ∈ S, a j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, ENNReal.rpow_add _ _ hQ hQ']

theorem balancedCut_total_weight {K : ℕ} (hK : 2 ≤ K) :
    (∑ _C : BalancedCut K, balancedCutWeight K) * (K^2/4 : ℕ) = (K.choose 2 : ℝ) := by
  have hst : 0 < K^2/4 := by
    rw [← balanced_side_product]
    exact Nat.mul_pos (by omega) (by omega)
  have hC : 0 < (balancedCuts K).card := by
    by_contra! h
    have hn := Nat.eq_zero_of_le_zero h
    have hw := balancedCutWeight_pos hK
    simp [balancedCutWeight, hn] at hw
  have hst' : ((K^2/4 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hst.ne'
  have hc' : ((balancedCuts K).card : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, balancedCutWeight]
  field_simp

/-- If crossing the distinguished edge improves a factor by Q^(−δ), the full
product gains exactly Q^(−δ), while the unconditioned exponents sum to −L. -/
theorem pinned_exponent_product {K : ℕ} (hK : 2 ≤ K) (e : UnorderedSimplexEdge K)
    (Q D : ℝ≥0∞) (hQ : Q ≠ 0) (hQ' : Q ≠ ⊤) (δ : ℝ) :
    (∏ C : BalancedCut K, (D * Q^(
      if e ∈ cutCoordinates C then -(((K^2/4 : ℕ) : ℝ)+δ)
      else -((K^2/4 : ℕ) : ℝ)))^(balancedCutWeight K)) =
      (D^(balancedCutWeight K))^((balancedCuts K).card) *
        Q^(-((K.choose 2 : ℝ)+δ)) := by
  classical
  let a : ℝ := (K^2/4 : ℕ)
  let w := balancedCutWeight K
  let v (C : BalancedCut K) : ℝ := if e ∈ cutCoordinates C then -(a+δ) else -a
  change (∏ C, (D*Q^(v C))^w) = _
  have hw : 0 ≤ w := (balancedCutWeight_pos hK).le
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hw, ← ENNReal.rpow_mul]
  rw [Finset.prod_mul_distrib, prod_fixed_base _ Q hQ hQ']
  have hconst : (∏ _C : BalancedCut K, D^w) = (D^w)^((balancedCuts K).card) := by simp
  rw [hconst]
  congr 2
  have hcross : (∑ C : BalancedCut K, if e ∈ cutCoordinates C then δ*w else 0) = δ := by
    have h := congrArg (fun t : ℝ => δ*t) (balancedCut_weight_sum_at_edge hK e)
    simpa only [Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero, mul_one, w] using h
  have hsum : (∑ _C : BalancedCut K, a*w) = (K.choose 2 : ℝ) := by
    rw [← Finset.mul_sum]
    exact (mul_comm _ _).trans (balancedCut_total_weight hK)
  calc
    (∑ C : BalancedCut K, v C * w) =
        ∑ C : BalancedCut K, (-(a*w) - (if e ∈ cutCoordinates C then δ*w else 0)) := by
      apply Finset.sum_congr rfl
      intro C _
      by_cases h : e ∈ cutCoordinates C <;> simp only [v, h, if_true, if_false] <;> ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsum, hcross]; ring

end
end LottTheorems.Simplex
