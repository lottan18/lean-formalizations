import Progressions.Sieve
import Mathlib.RingTheory.Coprime.Lemmas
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
namespace Progressions.PrimeBounds


def smallPrimes (U : ℝ) : Finset ℕ :=
  (range (⌊U⌋₊+1)).filter Nat.Prime

@[simp] theorem mem_smallPrimes {p : ℕ} {U : ℝ} :
    p ∈ smallPrimes U ↔ p.Prime ∧ (p:ℝ) ≤ U := by
  simp only [smallPrimes,mem_filter,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨ha,hp⟩
    exact ⟨hp,(Nat.le_floor_iff' hp.ne_zero).mp ha⟩
  · exact fun ⟨hp,ha⟩ => ⟨(Nat.le_floor_iff' hp.ne_zero).mpr ha,hp⟩

theorem prod_prime_pow_dvd {s : Finset ℕ} {v : ℕ → ℕ} {M : ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hv : ∀ p ∈ s, p ^ v p ∣ M) :
    ∏ p ∈ s, p^v p ∣ M := by
  rw [← Int.natCast_dvd_natCast,Nat.cast_prod]
  apply prod_dvd_of_coprime
  · intro p hp q hq hpq
    exact (Nat.coprime_pow_primes _ _ (hs p hp) (hs q hq) hpq).isCoprime
  · exact fun p hp => Int.natCast_dvd_natCast.mpr (hv p hp)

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

end Progressions.PrimeBounds
/-! Two-sided bounds of Mertens type for the prime products. -/
noncomputable section
open Real Finset
namespace Progressions.PrimeBounds

theorem inv_prime_le_half {p : ℕ} (hp : p.Prime) : (p:ℝ)⁻¹ ≤ 1/2 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

private theorem compare_factor {p : ℕ} (hp : p.Prime) {δ : ℝ} (hδ : 0 < δ) :
    (1 - (p:ℝ)⁻¹)⁻¹ ≤ exp (2 * δ * (log p / p)) * (1 - (p:ℝ)^(-1-δ))⁻¹ := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have h1 := inv_prime_le_half hp
  have hlog := log_pos hp1
  have hpow : (p:ℝ)^(-1-δ) = (p:ℝ)⁻¹ * exp (-(δ * log p)) := by
    rw [sub_eq_add_neg,Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]
    ring_nf
  have hpos : 0 < 1 - (p:ℝ)^(-1-δ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by linarith) hpos,one_mul]
  have h2 := Real.add_one_le_exp (-(δ*log p))
  have h3 := Real.add_one_le_exp (2*δ*(log p/p))
  rw [hpow]
  apply le_trans _ (mul_le_mul_of_nonneg_right h3 (by linarith))
  rw [div_eq_mul_inv]
  have hx := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hp0.le)
  have hy := mul_le_mul_of_nonneg_left h1
    (show (0:ℝ) ≤ 2*δ*log p*(p:ℝ)⁻¹ by positivity)
  nlinarith

def mertensConstant := exp 4 * (1 + (log 2)⁻¹)

theorem mertensConstant_pos : 0 < mertensConstant := by
  have h := log_pos (show (1:ℝ) < 2 by norm_num)
  unfold mertensConstant
  positivity

theorem mertens_upper {U : ℝ} (hU : 2 ≤ U) :
    ∏ p ∈ smallPrimes U, (1 - (p:ℝ)⁻¹)⁻¹ ≤ mertensConstant * log U := by
  have hlog := log_pos (show 1 < U by linarith)
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  let δ := (log U)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hb : 2 * δ * (∑ p ∈ smallPrimes U, log (p:ℝ) / p) ≤ 4 := by
    refine (mul_le_mul_of_nonneg_left (weighted_prime_sum hU) (by positivity : 0 ≤ 2*δ)).trans_eq ?_
    unfold δ
    field_simp
    norm_num
  calc
    _ ≤ ∏ p ∈ smallPrimes U, (exp (2*δ*(log p/p)) * (1 - (p:ℝ)^(-1-δ))⁻¹) := by
      apply prod_le_prod
      · intro p hp
        exact inv_nonneg.mpr (by linarith [inv_prime_le_half (mem_smallPrimes.mp hp).1])
      · intro p hp
        exact compare_factor (mem_smallPrimes.mp hp).1 hδ
    _ ≤ exp 4 * (1 + 1/δ) := by
      rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
      apply mul_le_mul (Real.exp_le_exp.mpr hb) (euler_shifted U hδ) _ (exp_pos _).le
      apply prod_nonneg
      intro p hp
      exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast (mem_smallPrimes.mp hp).1.one_lt) (by linarith)).le)
    _ ≤ _ := by
      rw [mertensConstant,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      have h1 : 1 ≤ (log 2)⁻¹ * log U :=
        (one_le_inv_mul₀ h2).mpr (log_le_log (by norm_num) hU)
      simp only [δ,one_div,inv_inv]
      linarith


end Progressions.PrimeBounds
