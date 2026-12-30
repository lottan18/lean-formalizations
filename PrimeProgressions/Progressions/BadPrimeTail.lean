import Progressions.BadPrimeExp

/-! Summing the local majorants. The term involving incomplete residue
classes costs only a power of log Z divided by the shortest interval. -/

open Finset Real PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BadPrime
open PrimeBounds

open Filter
open scoped Topology
variable {w k : ℕ} {S : Finset ℕ} {Z : ℝ}

/-- The contribution of the reciprocal-prime term can be majorized by an
absolutely summable series over all positive integers. -/
theorem weight_summable (k : ℕ) (hk : 0 < k) :
    Summable (fun p : ℕ => weight k p / p) := by
  let ε := (1/2:ℝ)/k
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε * k = (1:ℝ)/2 := div_mul_cancel₀ _ (by positivity)
  have hs := (Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)).mul_left
    (factor k / ε^k)
  apply Summable.of_nonneg_of_le (fun p => div_nonneg (weight_nonneg k p)
    (Nat.cast_nonneg _)) _ hs
  intro p
  have hf := factor_nonneg k
  rcases p.eq_zero_or_pos with h|hp
  · subst p
    simp only [Nat.cast_zero,div_zero]
    positivity
  have hp' : 0 < (p:ℝ) := by positivity
  have hb := pow_le_pow_left₀ (log_natCast_nonneg p)
    (log_le_rpow_div hp'.le hε) k
  rw [div_pow,← Real.rpow_mul_natCast hp'.le,he] at hb
  unfold weight
  calc
    _ ≤ factor k * (((p:ℝ)^(1/2:ℝ)/ε^k)/p)/p := by gcongr
    _ = _ := by
      rw [show (-3/2:ℝ) = (1/2:ℝ) - (↑(2:ℕ):ℝ) by norm_num,
        Real.rpow_sub hp',Real.rpow_natCast]
      ring

def tail (k w : ℕ) :=
  (∑' p : ℕ, weight k p / p) - (∑ p ∈ range (w+1), weight k p / p)

theorem tail_zero (hk : 0 < k) : Tendsto (tail k) atTop (𝓝 0) := by
  have hh := (weight_summable k hk).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht := (tendsto_const_nhds (x := ∑' p : ℕ, weight k p / p)).sub hh
  rw [sub_self] at ht
  exact ht

theorem weight_tail (hk : 0 < k) (h : ∀ p ∈ S, w < p) :
    ∑ p ∈ S, weight k p / p ≤ tail k w := by
  have hd : Disjoint S (range (w+1)) :=
    disjoint_left.mpr fun p hp hx => (h p hp).not_ge (Nat.lt_succ_iff.mp (mem_range.mp hx))
  rw [tail,le_sub_iff_add_le,← sum_union hd]
  exact (weight_summable k hk).sum_le_tsum _ fun p _ =>
    div_nonneg (weight_nonneg k p) (Nat.cast_nonneg _)

theorem weight_upper (hk : 0 < k) (hz : 2 ≤ Z) (hs : S ⊆ smallPrimes Z) :
    ∑ p ∈ S, weight k p ≤ 2 * factor k * (log Z)^k := by
  obtain _|k := k
  · exact (Nat.not_lt_zero _ hk).elim
  have hlog := log_nonneg (by linarith : 1 ≤ Z)
  have hf := factor_nonneg (k+1)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => weight_nonneg _ _))
  calc
    _ ≤ ∑ p ∈ smallPrimes Z, factor (k+1) * (log Z)^k * (log p / p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,hpZ⟩ := mem_smallPrimes.mp hp
      have hpos := hp.pos
      rw [weight,pow_succ,mul_div_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (log_natCast_nonneg _) (log_le_log (by positivity) hpZ) _)
        (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))) hf
    _ ≤ factor (k+1) * (log Z)^k * (2 * log Z) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted_prime_sum hz) (by positivity)
    _ = _ := by rw [pow_succ]; ring

end Progressions.BadPrime

