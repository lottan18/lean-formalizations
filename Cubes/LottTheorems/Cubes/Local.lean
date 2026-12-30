import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Local arithmetic factors for cubes

Fan, Lott, Magyar, Matolcsi and Ruzsa, *On the van der Corput property for
cubes*, arXiv:2611.05267v2. We prove Lemma 3.3 and the consequences of the
explicit coefficient formula (19) used to truncate the weight in (21).
-/

noncomputable section

namespace LottTheorems.Cubes

/-- The choice of local parameter in (12). -/
def gamma (p : ℕ) : ℝ :=
  if p = 3 then 1 / 2 else (1 + 2 * Real.sqrt p) / (p + 2 * Real.sqrt p)

private theorem le_neg_third_of_cube {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d)
    (h : x^3 ≤ d⁻¹) : x ≤ d ^ (-(1 / 3) : ℝ) := by
  rw [Real.rpow_neg_eq_inv_rpow, one_div,
    Real.le_rpow_inv_iff_of_pos hx (inv_nonneg.mpr hd.le) (by norm_num : (0 : ℝ) < 3)]
  norm_cast

/-- Lemma 3.3(i), the AM–GM step at the two powers of p. -/
theorem two_mul_sqrt_le_thirds {p : ℝ} (hp : 0 < p) :
    2 * Real.sqrt p ≤ p ^ (2/3 : ℝ) + p ^ (1/3 : ℝ) := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (Real.rpow_nonneg hp.le (2/3)) (Real.rpow_nonneg hp.le (1/3)) (by norm_num)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity),
    ← Real.rpow_add hp, show (2/3+1/3 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  linarith

private theorem gamma_bounds_aux {p : ℕ} (hp : p.Prime) :
    1 / (p : ℝ) < gamma p ∧ gamma p < 1 ∧ gamma p ≤ (p : ℝ)^(-(1/3):ℝ) := by
  by_cases h3 : p = 3
  · subst p
    refine ⟨by norm_num [gamma], by norm_num [gamma], ?_⟩
    exact le_neg_third_of_cube (by norm_num [gamma]) (by norm_num) (by norm_num [gamma])
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  let t := Real.sqrt p
  have ht : 1 < t := by
    dsimp [t]
    simpa using (Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hp')
  have hp0 : (0 : ℝ) < p := by linarith
  have hden : 0 < (p : ℝ) + 2*t := by linarith
  change 1 / (p : ℝ) < (if p = 3 then 1/2 else (1+2*t)/(p+2*t)) ∧ _
  simp only [if_neg h3, gamma, show Real.sqrt p = t from rfl]
  refine ⟨(div_lt_div_iff₀ hp0 hden).2 ?_, (div_lt_one hden).2 (by linarith), ?_⟩
  · nlinarith [mul_pos (sub_pos.mpr hp') (by linarith : 0 < t)]
  · let u := (p : ℝ) ^ (1/3 : ℝ)
    have hu : 1 < u := Real.one_lt_rpow hp' (by norm_num)
    have hu₀ : 0 < u := by linarith
    have hfac : (u-1)*((p:ℝ)^(2/3:ℝ)+u) = p-u := by
      have hu₂ : (p:ℝ)^(2/3:ℝ) = u*u := by
        rw [show (2/3:ℝ) = 1/3 + 1/3 by norm_num, Real.rpow_add hp0]
      have hu₃ : u*((p:ℝ)^(2/3:ℝ)) = p := by
        rw [show u = (p:ℝ)^(1/3:ℝ) from rfl, ← Real.rpow_add hp0,
          show (1/3+2/3:ℝ) = 1 by norm_num, Real.rpow_one]
      linarith only [hu₂, hu₃]
    have hmul := (mul_le_mul_of_nonneg_left (two_mul_sqrt_le_thirds hp0)
      (sub_nonneg.mpr hu.le)).trans_eq hfac
    rw [Real.rpow_neg hp0.le, ← one_div]
    apply (div_le_div_iff₀ hden hu₀).2
    change (u-1)*(2*t) ≤ (p:ℝ)-u at hmul
    linarith only [hmul]

/-- Lemma 3.3(i). -/
theorem gamma_bounds {p : ℕ} (hp : p.Prime) :
    1 / (p : ℝ) < gamma p ∧ gamma p ≤ (p : ℝ) ^ (-(1 / 3) : ℝ) := by
  exact ⟨(gamma_bounds_aux hp).1, (gamma_bounds_aux hp).2.2⟩

/-- Lemma 3.3(ii). -/
theorem gamma_lt_two_mul_neg_half {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) :
    gamma p < 2 * (p : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ht : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  rw [gamma, if_neg h3, Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    div_lt_div_iff₀ (by positivity) ht]
  nlinarith [Real.sq_sqrt hp0.le]

/-- The prime-power coefficient from (19), with the trivial level set to one. -/
def primePowerCoefficient (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((p : ℝ) * gamma p - 1) / (p - 1) * (gamma p)^k

theorem primePowerCoefficient_bounds {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 < primePowerCoefficient p k ∧ primePowerCoefficient p k ≤ (gamma p)^k := by
  obtain ⟨hl, hu, _⟩ := gamma_bounds_aux hp
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hg : 0 < gamma p := (one_div_pos.mpr hp0).trans hl
  have hg' := (div_lt_iff₀ hp0).1 hl
  cases k with
  | zero => simp [primePowerCoefficient]
  | succ k =>
    have hc : 0 < ((p : ℝ) * gamma p - 1) / (p - 1) :=
      div_pos (by nlinarith only [hg']) (by linarith)
    have hc' : ((p : ℝ) * gamma p - 1) / (p - 1) ≤ gamma p := by
      apply (div_le_iff₀ (by linarith : (0 : ℝ) < p - 1)).2
      linarith
    exact ⟨mul_pos hc (pow_pos hg k), by
      simpa [primePowerCoefficient, pow_succ, mul_comm] using
        mul_le_mul_of_nonneg_right hc' (pow_nonneg hg.le k)⟩

/-- The product of the coefficients (19) over the exact prime-power divisors of d. -/
def coefficient (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, primePowerCoefficient p (d.factorization p)

@[simp] theorem coefficient_one : coefficient 1 = 1 := by simp [coefficient]

private theorem coefficient_cube_bound {d : ℕ} (hd : d ≠ 0) :
    (coefficient d)^3 ≤ (d : ℝ)⁻¹ := by
  have hdprod : (∏ p ∈ d.primeFactors, (p : ℝ)^(d.factorization p)) = (d : ℝ) := by
    exact_mod_cast (Nat.prod_factorization_pow_eq_self hd)
  rw [coefficient, ← Finset.prod_pow, ← hdprod, ← Finset.prod_inv_distrib]
  apply Finset.prod_le_prod
  · intro p h
    exact pow_nonneg (primePowerCoefficient_bounds (Nat.prime_of_mem_primeFactors h) _).1.le 3
  · intro p h
    have hp := Nat.prime_of_mem_primeFactors h
    obtain ⟨hb, hbg⟩ := primePowerCoefficient_bounds hp (d.factorization p)
    have hγ : 0 ≤ gamma p := by
      have h0 : 0 ≤ 1 / (p : ℝ) := by positivity
      exact h0.trans (gamma_bounds_aux hp).1.le
    have hc : gamma p ^ 3 ≤ (p:ℝ)⁻¹ := by
      have h := pow_le_pow_left₀ hγ (gamma_bounds hp).2 3
      rw [← Real.rpow_mul_natCast (by positivity), show (-(1/3:ℝ)) * (↑(3:ℕ)) = -1 by norm_num,
        Real.rpow_neg_one] at h
      exact h
    calc
      (primePowerCoefficient p (d.factorization p))^3 ≤ ((gamma p)^(d.factorization p))^3 :=
        pow_le_pow_left₀ hb.le hbg _
      _ = ((gamma p)^3)^(d.factorization p) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ ((p : ℝ)⁻¹)^(d.factorization p) := pow_le_pow_left₀ (pow_nonneg hγ 3) hc _
      _ = _ := by rw [inv_pow]

/-- Equation (20), including positivity for every positive d. -/
theorem coefficient_bounds {d : ℕ} (hd : d ≠ 0) :
    0 < coefficient d ∧ coefficient d ≤ (d : ℝ) ^ (-(1 / 3) : ℝ) := by
  have hb : 0 < coefficient d := Finset.prod_pos fun p h =>
    (primePowerCoefficient_bounds (Nat.prime_of_mem_primeFactors h) _).1
  exact ⟨hb, le_neg_third_of_cube hb.le (by exact_mod_cast Nat.pos_of_ne_zero hd)
    (coefficient_cube_bound hd)⟩

/-- The support bound immediately following (21). -/
theorem coefficient_support {d : ℕ} (hd : d ≠ 0) {R : ℝ} (hR : 1 ≤ R)
    (h : R⁻¹ ≤ coefficient d) : (d : ℝ) ≤ R^3 := by
  have hR' : 0 < R := by linarith
  have h₁ := (pow_le_pow_left₀ (inv_pos.mpr hR').le h 3).trans (coefficient_cube_bound hd)
  rw [inv_pow] at h₁
  exact (inv_le_inv₀ (pow_pos hR' 3) (by exact_mod_cast Nat.pos_of_ne_zero hd)).mp h₁

/-- The Ramanujan sum at a prime power, in the divisor form of (16). -/
def primePowerRamanujan (p n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (if p^(k+1) ∣ n then (p : ℝ)^(k+1) else 0) -
      (if p^k ∣ n then (p : ℝ)^k else 0)

/-- The density (8). At each new level only the old zero residue changes.
This definition also covers the integer n = 0. -/
def localWeight (p n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    if p^(k+1) ∣ n then (p * gamma p)^(k+1)
    else if p^k ∣ n then (p * (1 - gamma p) / (p - 1)) * (p * gamma p)^k
    else localWeight p n k

theorem localWeight_of_dvd {p n k : ℕ} (h : p^k ∣ n) :
    localWeight p n k = (p * gamma p)^k := by
  cases k <;> simp [localWeight, h]

theorem localWeight_of_exact_power {p n j K : ℕ} (hj : j < K)
    (hlo : p^j ∣ n) (hhi : ¬p^(j+1) ∣ n) :
    localWeight p n K = (p * (1 - gamma p) / (p - 1)) * (p * gamma p)^j := by
  induction K with
  | zero => omega
  | succ k ih =>
    have hn : ¬p^(k+1) ∣ n := fun h => hhi ((pow_dvd_pow p (by omega)).trans h)
    rcases Nat.eq_or_lt_of_le (by omega : j ≤ k) with heq | hlt
    · subst k
      simp [localWeight, hlo, hhi]
    · have hk : ¬p^k ∣ n := fun h => hhi ((pow_dvd_pow p (by omega)).trans h)
      simpa [localWeight, hn, hk] using ih hlt

/-- The valuation-shell expression (13). U s denotes the normalized unit sum at level s. -/
def shellWitness (γ : ℝ) (U : ℕ → ℝ) (m : ℕ) : ℝ :=
  γ^((m+2)/3) + (1-γ) * ∑ j ∈ Finset.range ((m+2)/3), γ^j * U (m-3*j)

/-- Removing the first valuation shell lowers the conductor exponent by three. -/
theorem shellWitness_add_three (γ : ℝ) (U : ℕ → ℝ) (m : ℕ) :
    shellWitness γ U (m+3) = (1-γ) * U (m+3) + γ * shellWitness γ U m := by
  have hd : (m+3+2)/3 = (m+2)/3 + 1 := by omega
  have hshift (j : ℕ) : m+3-3*(j+1) = m-3*j := by omega
  simp only [shellWitness, hd, Finset.sum_range_succ', hshift, pow_succ, pow_zero,
    mul_zero, Nat.sub_zero, one_mul]
  have hsum : (∑ j ∈ Finset.range ((m+2)/3), γ^j * γ * U (m-3*j)) =
      γ * ∑ j ∈ Finset.range ((m+2)/3), γ^j * U (m-3*j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  ring

/-- The vanishing part of Lemma 3.1 implies the three-step recurrence (10)
for the shell expression. -/
theorem shellWitness_recurrence (γ : ℝ) (U : ℕ → ℝ) (hU : ∀ m, U (m+3) = 0) (m : ℕ) :
    shellWitness γ U (m+3) = γ * shellWitness γ U m := by
  simp [shellWitness_add_three, hU]

/-- Positivity at levels one and two propagates to all levels once the higher
unit sums vanish. This isolates the algebraic step in Lemma 3.2. -/
theorem shellWitness_nonneg {γ : ℝ} (hγ : 0 ≤ γ) {U : ℕ → ℝ}
    (hU : ∀ m, U (m+3) = 0)
    (h1 : 0 ≤ γ + (1-γ)*U 1) (h2 : 0 ≤ γ + (1-γ)*U 2) (m : ℕ) :
    0 ≤ shellWitness γ U m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | ⟨_ | ⟨_ | m⟩⟩
    · simp [shellWitness]
    · simpa [shellWitness] using h1
    · simpa [shellWitness] using h2
    · rw [shellWitness_recurrence γ U hU m]
      exact mul_nonneg hγ (ih m (by omega))

/-- The local choice (12) makes the shell expression nonnegative at every
level, assuming the unit-sum estimates from Lemma 3.1. -/
theorem shellWitness_gamma_nonneg {p : ℕ} (hp : p.Prime) (U : ℕ → ℝ)
    (hvan : ∀ m, U (m+3) = 0)
    (hthree : p = 3 → -1 ≤ U 1 ∧ -1 ≤ U 2)
    (hother : p ≠ 3 → -(1+2*Real.sqrt p) / (p-1) ≤ U 1 ∧ U 2 = 0)
    (m : ℕ) : 0 ≤ shellWitness (gamma p) U m := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hγ : 0 < gamma p := (one_div_pos.mpr hp0).trans (gamma_bounds_aux hp).1
  have hγ' : 0 ≤ 1-gamma p := sub_nonneg.mpr (gamma_bounds_aux hp).2.1.le
  apply shellWitness_nonneg hγ.le hvan
  · by_cases h3 : p = 3
    · obtain ⟨hb, _⟩ := hthree h3
      simp only [gamma, if_pos h3]
      linarith
    · have hbal : gamma p + (1-gamma p)* (-(1+2*Real.sqrt p) / (p-1)) = 0 := by
        rw [gamma, if_neg h3]
        have ha : 0 < (p : ℝ) + 2*Real.sqrt p := by positivity
        field_simp [ha.ne', (sub_pos.mpr hp').ne']
        ring
      linarith only [hbal, mul_le_mul_of_nonneg_left (hother h3).1 hγ']
  · by_cases h3 : p = 3
    · obtain ⟨_, hb⟩ := hthree h3
      simp only [gamma, if_pos h3]
      linarith
    · simpa [(hother h3).2] using hγ.le

end LottTheorems.Cubes

