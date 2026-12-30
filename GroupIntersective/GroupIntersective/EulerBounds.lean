import GroupIntersective.Sieve
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Factorization

/-! Background for the prime products of Lemma 6.4 and Appendix A.
An elementary logarithmic derivative estimate via factorial divisibility,
and the finite Euler product at exponent 1+δ. -/
noncomputable section
open Real Finset
open scoped Nat
namespace GroupIntersective

private theorem pow_dvd_fact {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p^(n / p) ∣ n ! := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n),
    Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
  simpa only [pow_one] using single_le_sum (f:=fun i => n / p^i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p n + 2) from mem_Ico.mpr ⟨le_rfl, by omega⟩)

theorem weighted_prime_sum {U : ℝ} (hU : 2 ≤ U) :
    ∑ p ∈ smallPrimes U, log (p:ℝ) / p ≤ 2*log U := by
  let n := ⌊U⌋₊
  have hn : 2 ≤ n := (Nat.le_floor_iff (by linarith : 0 ≤ U)).mpr (by norm_num; exact hU)
  have hnU : (n:ℝ) ≤ U := Nat.floor_le (by linarith)
  have he : ∏ p ∈ smallPrimes U, p ^ (n / p) ∣ n ! :=
    prod_prime_pow_dvd (fun _ hp => (mem_smallPrimes.mp hp).1)
      fun _ hp => pow_dvd_fact (mem_smallPrimes.mp hp).1 n
  have hd := (Nat.le_of_dvd (Nat.factorial_pos n) he).trans (Nat.factorial_le_pow n)
  have hx : 0 < ∏ p ∈ smallPrimes U, (p:ℝ) ^ (n / p) := by
    apply prod_pos
    intro p hp
    have := (mem_smallPrimes.mp hp).1.pos
    positivity
  have ht := log_le_log hx (show (∏ p ∈ smallPrimes U, (p:ℝ) ^ (n / p)) ≤ (n:ℝ)^n by
    exact_mod_cast hd)
  rw [log_prod (fun p hp => by have := (mem_smallPrimes.mp hp).1.pos; positivity),log_pow] at ht
  simp only [log_pow] at ht
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_left_comm (n:ℝ) 2]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (log_le_log hn' hnU) hn'.le) (show (0:ℝ) ≤ 2 by norm_num))
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2 by norm_num))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  have hp' := (mem_smallPrimes.mp hp).1
  have hp0 := hp'.pos
  have hpn : p ≤ n := (Nat.le_floor_iff' hp'.ne_zero).mpr (mem_smallPrimes.mp hp).2
  have hd1 := (Nat.le_div_iff_mul_le hp0).mpr (show 1*p ≤ n by simpa using hpn)
  have hd2 : n ≤ 2 * (n / p) * p := by
    have h1 := Nat.div_add_mod n p
    have h2 := Nat.mod_lt n hp0
    have h3 := Nat.mul_le_mul_right p hd1
    nlinarith
  rw [mul_div_left_comm,mul_comm (log _),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast hp'.one_le))
  rw [div_le_iff₀ (by positivity : (0:ℝ) < p)]
  exact_mod_cast hd2

def powerHom (r : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ)^r
  map_one' := by simp
  map_mul' n m := by rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

@[simp] theorem powerHom_apply (r : ℝ) (n : ℕ) : powerHom r n = (n:ℝ)^r := rfl

private theorem power_tsum {δ : ℝ} (hδ : 0 < δ) :
    ∑' n : ℕ, (n:ℝ)^(-1-δ) ≤ 1 + 1/δ := by
  have hs := Real.summable_nat_rpow.mpr (by linarith : -1-δ < -1)
  have hr : -1-δ ≠ 0 := by linarith
  apply hs.tsum_le_of_sum_range_le
  intro v
  rcases v with _|(_|n)
  · simp; positivity
  · simp [Real.zero_rpow hr]; positivity
  have hn : 1 ≤ n+1 := by omega
  have hn' : (1:ℝ) ≤ (↑(n+1:ℕ) : ℝ) := by exact_mod_cast hn
  have hf : AntitoneOn (fun x : ℝ => x^(-1-δ)) (Set.Icc ((1:ℕ):ℝ) ↑(n+1:ℕ)) :=
    fun _ ha _ _ hab => Real.rpow_le_rpow_of_nonpos
      (lt_of_lt_of_le (by norm_num) ha.1) hab (by linarith)
  have ht := hf.sum_le_integral_Ico hn
  rw [Nat.cast_one,integral_rpow (Or.inr ⟨by linarith,by
      rw [Set.uIcc_of_le hn']; simp⟩),show -1-δ+1 = -δ by ring,Real.one_rpow] at ht
  rw [sum_range_succ',Nat.cast_zero,Real.zero_rpow hr,add_zero,
    ← sum_range_add_sum_Ico _ hn,sum_range_one,zero_add,Nat.cast_one,Real.one_rpow]
  apply add_le_add le_rfl
  apply ht.trans
  rw [div_neg,← neg_div,neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hδ.le

theorem euler_shifted (U : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∏ p ∈ smallPrimes U, (1 - (p:ℝ)^(-1-δ))⁻¹ ≤ 1 + 1/δ := by
  have hs : Summable (powerHom (-1-δ)) := Real.summable_nat_rpow.mpr (by linarith)
  change ∏ p ∈ (range (⌊U⌋₊+1)).filter Nat.Prime, (1 - powerHom (-1-δ) p)⁻¹ ≤ _
  rw [EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hs]
  exact (hs.tsum_subtype_le _ _ (fun n => by rw [powerHom_apply]; positivity)).trans (power_tsum hδ)

end GroupIntersective
