import Progressions.TwinMass
import Progressions.Mertens

/-! Summing the error for the primes which can spoil roughness on
(N, 2N]. The explicit bound is uniform over the upper exponent, including
when the interval of primes is empty. -/

open Finset Filter Real
open scoped Topology
noncomputable section
namespace Progressions.Twins
open PrimeBounds

variable {w N : ℕ} {ε δ η : ℝ}

/-- Elementary bound for the tail left by the lower prime cutoff. -/
theorem reciprocal_square_tail (hw : 0 < w) (M : ℕ) :
    ∑ p ∈ (Ioc w M).filter Nat.Prime, (1/(p:ℝ))^2 ≤ 1/(w:ℝ) := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime (Ioc w M))
    (fun p _ _ => sq_nonneg (1/(p:ℝ))))
  rcases le_total M w with h|h
  · rw [Ioc_eq_empty_of_le h,sum_empty]
    positivity
  have he : Ioc w M = Ico (w+1) (M+1) := by
    ext n
    simp only [mem_Ioc,mem_Ico]
    omega
  rw [he,← sum_Ico_add]
  apply le_trans (b := ∑ p ∈ Ico w M, (-(1/((p+1:ℕ):ℝ)) - -(1/(p:ℝ))))
  · apply sum_le_sum
    intro p hp
    have hp' : 0 < p := hw.trans_le (mem_Ico.mp hp).1
    rw [Nat.add_comm 1 p,Nat.cast_add,Nat.cast_one]
    field_simp
    nlinarith
  rw [sum_Ico_sub (fun n => -(1/(n:ℝ))) h]
  linarith [show (0:ℝ) ≤ 1/M by positivity]

private theorem log_cutoff (hN : 2 ≤ N) (hε : 0 ≤ ε) :
    log ((2*(N:ℝ))^ε) ≤ 2*ε * log N := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  rw [log_rpow (by positivity),log_mul (by norm_num) (by linarith)]
  linarith [mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ)<2) hn) hε]

private theorem log_sum_cutoff (hN : 2 ≤ N) (hε : 0 ≤ ε) (w : ℕ) :
    ∑ p ∈ (Ioc w ⌊(2*(N:ℝ))^ε⌋₊).filter Nat.Prime, log p / p ≤ 4*ε*log N := by
  let Y := (2*(N:ℝ))^ε
  let S := (Ioc w ⌊Y⌋₊).filter Nat.Prime
  have hs : S ⊆ smallPrimes Y := by
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    exact mem_smallPrimes.mpr ⟨hpr,(Nat.le_floor_iff' hpr.ne_zero).mp (mem_Ioc.mp hp).2⟩
  rcases S.eq_empty_or_nonempty with he|⟨p,hp⟩
  · change ∑ p ∈ S, _ ≤ _
    rw [he,sum_empty]
    exact mul_nonneg (by positivity) (log_natCast_nonneg N)
  have hY := mem_smallPrimes.mp (hs hp)
  have hY' : 2 ≤ Y := le_trans (by exact_mod_cast hY.1.two_le : (2:ℝ) ≤ p) hY.2
  apply (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ =>
    div_nonneg (log_natCast_nonneg q) (Nat.cast_nonneg q))).trans
  apply (weighted_prime_sum hY').trans
  unfold Y
  linarith [log_cutoff hN hε]

private theorem log_square_cutoff (hN : 2 ≤ N) (hε : 0 ≤ ε) (w : ℕ) :
    ∑ p ∈ (Ioc w ⌊(2*(N:ℝ))^ε⌋₊).filter Nat.Prime,
      (log p / log N)^2 / p ≤ 8 * ε^2 := by
  have hpos := log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ)<N)
  apply le_trans (b := (2*ε/log N) *
    ∑ p ∈ (Ioc w ⌊(2*(N:ℝ))^ε⌋₊).filter Nat.Prime, log p / p)
  · rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    have hb := (Nat.le_floor_iff' hpr.ne_zero).mp (mem_Ioc.mp hp).2
    have hl := (log_le_log (by exact_mod_cast hpr.pos) hb).trans (log_cutoff hN hε)
    have ht : log p / log N ≤ 2*ε := (div_le_iff₀ hpos).mpr hl
    have hn := div_nonneg (log_natCast_nonneg p) hpos.le
    rw [sq]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hn)
      (Nat.cast_nonneg (α := ℝ) p)).trans_eq
    ring
  apply (mul_le_mul_of_nonneg_left (log_sum_cutoff hN hε w) (by positivity :
    0 ≤ 2*ε/log N)).trans_eq
  field_simp
  ring


/-- The weighted small-prime error is bounded by a quadratic term in the
roughness exponent plus a reciprocal tail from the lower cutoff. -/
theorem prime_sum_bound (hN : 2 ≤ N) (hw : 0 < w) (hε : 0 ≤ ε) :
    ∑ p ∈ (Ioc w ⌊(2*(N:ℝ))^ε⌋₊).filter Nat.Prime,
      (log p / log N + 1/(p:ℝ))^2 / p ≤ 16 * ε^2 + 2/w := by
  let S := (Ioc w ⌊(2*(N:ℝ))^ε⌋₊).filter Nat.Prime
  apply le_trans (b := ∑ p ∈ S, (2 * ((log p / log N)^2 / p) + 2 * (1/(p:ℝ))^2))
  · apply sum_le_sum
    intro p hp
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_le
    have hx : (log p / log N + 1/(p:ℝ))^2 ≤
        2 * (log p / log N)^2 + 2 * (1/(p:ℝ))^2 := by
      nlinarith [sq_nonneg (log p / log N - 1/(p:ℝ))]
    apply (div_le_div_of_nonneg_right hx (Nat.cast_nonneg p)).trans
    rw [add_div,mul_div_assoc]
    exact add_le_add le_rfl (div_le_self (by positivity) hp')
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  apply add_le_add
  · linarith [show (∑ p ∈ S, (log p / log N)^2 / p) ≤ 8 * ε^2 from log_square_cutoff hN hε w]
  · rw [show (2:ℝ)/w = 2*(1/w) by ring]
    exact mul_le_mul_of_nonneg_left (reciprocal_square_tail hw _) (by norm_num)

/-- A single threshold in N works simultaneously for every sufficiently
small exponent. The cutoff w can tend to infinity arbitrarily slowly. -/
theorem eventually_prime_sum {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ min 1 (δ/32) →
    ∑ p ∈ (Ioc (w N) ⌊(2*(N:ℝ))^ε⌋₊).filter Nat.Prime,
      (log p / log N + 1/(p:ℝ))^2 / p ≤ δ := by
  have ht : Tendsto (fun N => 2/(w N:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hw)
  filter_upwards [eventually_ge_atTop 2,hw.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (half_pos hδ))] with N hN hwN htN
  intro ε hε hε'
  apply (prime_sum_bound hN hwN hε).trans
  obtain ⟨ha,hb⟩ := le_min_iff.mp hε'
  nlinarith

theorem exists_prime_sum {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) (hδ : 0 < δ)
    (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < η ∧ ∀ᶠ N : ℕ in atTop,
    ∑ p ∈ (Ioc (w N) ⌊(2*(N:ℝ))^ε⌋₊).filter Nat.Prime,
      (log p / log N + 1/(p:ℝ))^2 / p ≤ δ := by
  let ε := min (η/2) (min 1 (δ/32))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη),?_⟩
  filter_upwards [eventually_prime_sum hw hδ] with N hN
  exact hN ε he.le (min_le_right _ _)

end Progressions.Twins
