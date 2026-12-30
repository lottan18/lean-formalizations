import FunctionFieldSarkozy.Coefficient

/-! The elementary reciprocal totient bound used at the end of Proposition 7.2. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset UniqueFactorizationMonoid Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

def factors (r : K[X]) := (primes K r.natDegree).filter (fun p => p ∣ r)

theorem factors_product {r : K[X]} (hm : r.Monic) (hs : Squarefree r) :
    ∏ p ∈ factors r, p = r := by
  have he : factors r = (normalizedFactors r).toFinset := by
    ext p
    rw [factors,mem_filter,mem_primes,Multiset.mem_toFinset,
      Polynomial.mem_normalizedFactors_iff hm.ne_zero]
    exact ⟨fun h => ⟨h.1.2.1,h.1.2.2,h.2⟩,fun h =>
      ⟨⟨natDegree_le_of_dvd h.2.2 hm.ne_zero,h.1,h.2.1⟩,h.2.2⟩⟩
  rw [he]
  have hh := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  change (((normalizedFactors r).toFinset.val).map id).prod = _
  simp only [Multiset.toFinset_val,hh.dedup,Multiset.map_id,prod_normalizedFactors_eq hm.ne_zero,hm.normalize_eq_self]

theorem factors_mass {r : K[X]} (hm : r.Monic) (hs : Squarefree r) :
    ∑ p ∈ factors r, p.natDegree = r.natDegree := by
  rw [← natDegree_prod (factors r) (fun p => p) (fun p hp =>
    (mem_primes.mp (mem_filter.mp hp).1).2.1.ne_zero),factors_product hm hs]

theorem factors_card {r : K[X]} (hm : r.Monic) (hs : Squarefree r) {δ : ℝ} (hδ : 0 < δ) :
    ((factors r).card:ℝ) ≤ J K ⌈1/δ⌉₊ + δ * r.natDegree := by
  let B := ⌈1/δ⌉₊
  have he (p : K[X]) (hp : p ∈ factors r) :
      (1:ℝ) ≤ (if p ∈ primes K B then 1 else 0) + δ*p.natDegree := by
    split
    · exact le_add_of_nonneg_right (by positivity)
    next hn =>
      have hh : B < p.natDegree := lt_of_not_ge (fun hl => hn
        (mem_primes.mpr ⟨hl,(mem_primes.mp (mem_filter.mp hp).1).2⟩))
      have ht : 1/δ ≤ p.natDegree := (Nat.le_ceil _).trans (by exact_mod_cast hh.le)
      rw [zero_add,mul_comm]
      exact (div_le_iff₀ hδ).mp ht
  have hf := sum_le_sum he
  rw [sum_add_distrib,← sum_filter,← mul_sum,← Nat.cast_sum,factors_mass hm hs,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at hf
  exact hf.trans (add_le_add_left (by exact_mod_cast
    (show ((factors r).filter (fun p => p ∈ primes K B)).card ≤ J K B from
      card_le_card (fun p hp => (mem_filter.mp hp).2))) _)

theorem muOverPhi_bound {r : K[X]} (hm : r.Monic) {δ : ℝ} (hδ : 0 < δ) :
    let q := (Fintype.card K:ℝ)
    |muOverPhi r| * q^r.natDegree ≤ q^((J K ⌈1/δ⌉₊:ℝ) + δ*r.natDegree) := by
  let q := (Fintype.card K:ℝ)
  have hq : 2 ≤ q := by unfold q; exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hp : 0 < q := by linarith
  have hq' : 1 ≤ q := by linarith
  unfold muOverPhi
  split
  next hs =>
    rw [← prod_filter,abs_prod]
    change (∏ p ∈ factors r, |aLambda (q^p.natDegree)|) * q^r.natDegree ≤ _
    have hd : q^r.natDegree = ∏ p ∈ factors r, q^p.natDegree := by
      rw [prod_pow_eq_pow_sum,factors_mass hm hs]
    rw [hd,← prod_mul_distrib]
    calc
      _ ≤ ∏ _p ∈ factors r, q := by
        first | apply prod_le_prod (by intros; positivity) | apply prod_le_prod₀ (by intros; positivity)
        intro p h
        have he : 2 ≤ q^p.natDegree := hq.trans (le_self_pow₀ hq'
          (mem_primes.mp (mem_filter.mp h).1).2.1.natDegree_pos.ne')
        have h0 : 0 < q^p.natDegree - 1 := by linarith
        apply le_trans _ hq
        rw [aLambda,abs_div,abs_neg,abs_one,abs_of_pos h0,div_mul_eq_mul_div,div_le_iff₀ h0]
        linarith
      _ = q^((factors r).card:ℝ) := by rw [prod_const,rpow_natCast]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hq' (factors_card hm hs hδ)
  · dsimp only
    rw [abs_zero,zero_mul]
    positivity

end
end FunctionFieldSarkozy.Paper
