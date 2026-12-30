import LottTheorems.Cubes.Local
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # The arithmetic mass in Lemma 4.1

The ratio of successive terms in the geometric majorant of the local Euler
factor is `p γ_p^(4+ε)`. Its sum over the primes converges. The exact multiplicative
function |μ| ∗ id gives p^k + p^(k-1) on p^k for k ≥ 1. This identifies the
Euler product used in the global bound.
-/

namespace LottTheorems.Cubes

noncomputable section

private theorem gamma_pos {p : ℕ} (hp : p.Prime) : 0 < gamma p :=
  (one_div_pos.mpr (by exact_mod_cast hp.pos)).trans (gamma_bounds hp).1

private theorem gamma_half_all {p : ℕ} (hp : p.Prime) :
    gamma p ≤ 2 * (p : ℝ) ^ (-(1 / 2) : ℝ) := by
  by_cases h : p = 3
  · subst p
    rw [gamma, if_pos rfl, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
  · exact (gamma_lt_two_mul_neg_half hp h).le

/-- The local ratio in the proof of Lemma 4.1. -/
def massRatio (ε : ℝ) (p : ℕ) := (p : ℝ) * gamma p ^ (4 + ε)

private theorem massRatio_le {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    massRatio ε p ≤ (2 : ℝ) ^ (-(1 / 3) : ℝ) ∧
    massRatio ε p ≤ (2 : ℝ) ^ (4 + ε) * (p : ℝ) ^ (-1 - ε / 2) := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 ≤ 4 + ε := by linarith
  have hg := gamma_pos hp
  constructor
  · calc
      massRatio ε p ≤ (p : ℝ) * ((p : ℝ) ^ (-(1 / 3) : ℝ)) ^ (4 + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg.le (gamma_bounds hp).2 hpos) hp₀.le
      _ = (p : ℝ) ^ (1 + (-(1 / 3)) * (4 + ε)) := by
        rw [Real.rpow_add hp₀, Real.rpow_one, Real.rpow_mul hp₀.le]
      _ ≤ (p : ℝ) ^ (-(1 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by norm_num) h₂ (by norm_num)
  · calc
      massRatio ε p ≤ (p : ℝ) * (2 * (p : ℝ) ^ (-(1 / 2) : ℝ)) ^ (4 + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg.le (gamma_half_all hp) hpos) hp₀.le
      _ = (2 : ℝ) ^ (4 + ε) * ((p : ℝ) * (p : ℝ) ^ ((-(1 / 2)) * (4 + ε))) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_mul hp₀.le]; ring
      _ = _ := by
        rw [← Real.rpow_one_add' hp₀.le (by linarith : 1 + (-(1 / 2)) * (4 + ε) ≠ 0)]
        congr 2
        ring

/-- The geometric majorants of the local Euler factors of Lemma 4.1 are
summable over all primes, including the exceptional prime three. -/
theorem summable_massRatio_tail (ε : ℝ) (hε : 0 < ε) :
    Summable (fun p : Nat.Primes ↦
      (1 + ((p : ℕ) : ℝ)⁻¹) * massRatio ε p / (1 - massRatio ε p)) := by
  let c := (2 : ℝ) ^ (-(1 / 3) : ℝ)
  have hc : c < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let C := 2 * (2 : ℝ) ^ (4 + ε) / (1-c)
  have series : Summable (fun p : Nat.Primes ↦ C * ((p : ℕ) : ℝ) ^ (-1 - ε/2)) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -1 - ε/2 < -1)).subtype Nat.Prime).mul_left C
  apply Summable.of_nonneg_of_le _ _ series
  · intro p
    obtain ⟨h, _⟩ := massRatio_le p.property hε
    have hr : 0 ≤ massRatio ε p := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (gamma_pos p.property).le _)
    exact div_nonneg (mul_nonneg (by positivity) hr) (sub_nonneg.mpr (h.trans hc.le))
  · intro p
    obtain ⟨hu, hdecay⟩ := massRatio_le p.property hε
    have hp : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.property.one_le
    have hr : 0 ≤ massRatio ε p := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (gamma_pos p.property).le _)
    have hden : 0 < 1 - massRatio ε p := sub_pos.mpr (hu.trans_lt hc)
    have hinv : ((p : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
    calc
      _ ≤ (2 * ((2 : ℝ) ^ (4 + ε) * ((p : ℕ) : ℝ) ^ (-1 - ε/2))) / (1-c) := by
        apply div_le_div₀ (by positivity) _ (by linarith) (by linarith)
        exact mul_le_mul (by linarith) hdecay hr (by norm_num)
      _ = _ := by dsimp [C]; ring

/-- The k+1 summand in the local Euler factor after the Rankin bound. -/
def localMassTerm (ε : ℝ) (p k : ℕ) : ℝ :=
  (primePowerCoefficient p (k+1)) ^ (4+ε) * ((p : ℝ) ^ (k+1) + (p : ℝ) ^ k)

private theorem localMass_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    localMassTerm ε p k ≤ ((1 + (p : ℝ)⁻¹) * massRatio ε p) * massRatio ε p ^ k := by
  have h₀ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  obtain ⟨hb, hu⟩ := primePowerCoefficient_bounds hp (k+1)
  have hg := gamma_pos hp
  calc
    _ ≤ ((gamma p ^ (k+1)) ^ (4+ε)) * ((p : ℝ) ^ (k+1) + (p : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb.le hu (by linarith)) (by positivity)
    _ = (gamma p ^ (4+ε)) ^ (k+1) * ((p : ℝ) ^ (k+1) + (p : ℝ) ^ k) := by
      rw [Real.rpow_pow_comm hg.le]
    _ = _ := by
      simp only [massRatio, mul_pow, pow_succ]
      field_simp [h₀.ne']

private theorem summable_local_mass_tails (ε : ℝ) (hε : 0 < ε) :
    Summable (fun p : Nat.Primes ↦ ∑' k : ℕ, localMassTerm ε p k) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_massRatio_tail ε hε)
  · intro p
    apply tsum_nonneg
    intro k
    exact mul_nonneg (Real.rpow_nonneg (primePowerCoefficient_bounds p.property _).1.le _)
      (by positivity)
  · intro p
    have hr : 0 ≤ massRatio ε p := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (gamma_pos p.property).le _)
    have hr' : massRatio ε p < 1 := (massRatio_le p.property hε).1.trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    have hmul := (hasSum_geometric_of_lt_one hr hr').mul_left
      ((1 + (((p : ℕ) : ℝ))⁻¹) * massRatio ε p)
    have hs : Summable (localMassTerm ε p) := Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (primePowerCoefficient_bounds p.property _).1.le _)
        (by positivity)) (localMass_le hε p.property) hmul.summable
    calc
      _ ≤ _ := hs.tsum_le_tsum (localMass_le hε p.property) hmul.summable
      _ = _ := by rw [hmul.tsum_eq]; rfl

/-- The exact Euler product in the proof of Lemma 4.1 converges. -/
theorem multipliable_mass_euler_factors (ε : ℝ) (hε : 0 < ε) :
    Multipliable (fun p : Nat.Primes ↦ 1 + ∑' k : ℕ, localMassTerm ε p k) :=
  Real.multipliable_one_add_of_summable (summable_local_mass_tails ε hε)

open ArithmeticFunction

private def mobiusAbs : ArithmeticFunction ℝ := ⟨fun m ↦ |(moebius m : ℝ)|, by simp⟩
private def realIdentity : ArithmeticFunction ℝ := ⟨fun m ↦ (m:ℝ), by simp⟩

/-- The inner divisor sum in (30), as a Dirichlet convolution. -/
def moebiusCost := mobiusAbs * realIdentity

theorem moebiusCost_apply (d : ℕ) :
    moebiusCost d = ∑ f ∈ d.divisors, |(moebius (d/f):ℝ)| * f := by
  rw [moebiusCost, ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal' (fun x y ↦ |(moebius x:ℝ)| * y)

theorem moebiusCost_mult : moebiusCost.IsMultiplicative := by
  unfold moebiusCost
  apply IsMultiplicative.mul
  · refine ⟨by simp [mobiusAbs, isMultiplicative_moebius.map_one], ?_⟩
    intro m n h
    simp [mobiusAbs, isMultiplicative_moebius.map_mul_of_coprime h, abs_mul]
  · exact ⟨by simp [realIdentity], fun {_ _} _ ↦ Nat.cast_mul _ _⟩

theorem moebiusCost_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    moebiusCost (p^(k+1)) = (p:ℝ)^(k+1) + (p:ℝ)^k := by
  rw [moebiusCost, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ mobiusAbs x * realIdentity y),
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [mobiusAbs, realIdentity, ArithmeticFunction.coe_mk]
  have hz (j : ℕ) : moebius (p^(j+1+1)) = 0 := by
    rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
  simp only [hz, Int.cast_zero, abs_zero, zero_mul, Finset.sum_const_zero, zero_add,
    pow_zero, Nat.div_one,
    show p^(k+1)/p = p^k by rw [pow_succ, Nat.mul_div_cancel _ hp.pos],
    isMultiplicative_moebius.map_one, pow_one, moebius_apply_prime hp]
  simp [add_comm]

/-- The nonnegative multiplicative summand after the Rankin bound. -/
def rankinMass (ε : ℝ) (d : ℕ) : ℝ :=
  coefficient d ^ (4+ε) * moebiusCost d

private theorem coefficient_nonnegative (d : ℕ) : 0 ≤ coefficient d := by
  exact Finset.prod_nonneg fun p hp ↦ (primePowerCoefficient_bounds (Nat.prime_of_mem_primeFactors hp) _).1.le

private theorem rankinMass_nonnegative (ε : ℝ) (d : ℕ) : 0 ≤ rankinMass ε d := by
  rw [rankinMass, moebiusCost_apply]
  exact mul_nonneg (Real.rpow_nonneg (coefficient_nonnegative _) _) (by positivity)

private theorem coefficient_factorization (d : ℕ) :
    coefficient d = d.factorization.prod primePowerCoefficient := rfl

private theorem rankinMass_mul (ε : ℝ) {m n : ℕ} (h : m.Coprime n) :
    rankinMass ε (m*n) = rankinMass ε m * rankinMass ε n := by
  have hb : coefficient (m*n) = coefficient m * coefficient n := by
    simpa only [coefficient_factorization, Nat.factorization_mul_of_coprime h] using
      Finsupp.prod_add_index_of_disjoint (f1 := m.factorization) (f2 := n.factorization)
        h.disjoint_primeFactors primePowerCoefficient
  rw [rankinMass, hb, Real.mul_rpow (coefficient_nonnegative _) (coefficient_nonnegative _),
    moebiusCost_mult.map_mul_of_coprime h]
  unfold rankinMass
  ring

private theorem rankinMass_one (ε : ℝ) : rankinMass ε 1 = 1 := by simp [rankinMass, moebiusCost_mult.map_one]

theorem rankinMass_prime_pow {p : ℕ} (hp : p.Prime) (ε : ℝ) (k : ℕ) :
    rankinMass ε (p^(k+1)) = localMassTerm ε p k := by
  have hb : coefficient (p^(k+1)) = primePowerCoefficient p (k+1) := by
    rw [coefficient_factorization, hp.factorization_pow, Finsupp.prod_single_index]
    rfl
  rw [rankinMass, hb, moebiusCost_prime_pow hp, localMassTerm]

private theorem summable_prime_rankinMass {p : ℕ} (hp : p.Prime) (ε : ℝ) (hε : 0 < ε) :
    Summable (fun k : ℕ ↦ rankinMass ε (p^k)) := by
  have hr : 0 ≤ massRatio ε p := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (gamma_pos hp).le _)
  have hr' : massRatio ε p < 1 := (massRatio_le hp hε).1.trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hgeom := (summable_geometric_of_lt_one hr hr').mul_left ((1 + (p : ℝ)⁻¹) * massRatio ε p)
  apply (summable_nat_add_iff 1).mp
  exact Summable.of_nonneg_of_le (fun _ ↦ rankinMass_nonnegative ..)
    (fun k ↦ (rankinMass_prime_pow hp ε k).trans_le (localMass_le hε hp k)) hgeom

private theorem rankinMass_prime_euler_eq (ε : ℝ) (hε : 0 < ε) :
    (fun p : Nat.Primes ↦ ∑' k : ℕ, rankinMass ε ((p : ℕ)^k)) =
      (fun p : Nat.Primes ↦ 1 + ∑' k : ℕ, localMassTerm ε p k) := by
  funext p
  rw [(summable_prime_rankinMass p.property ε hε).tsum_eq_zero_add]
  simp [rankinMass_one, rankinMass_prime_pow p.property]

/-- A uniform bound for finite partial sums of the Rankin majorant. -/
private theorem rankinMass_sum_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ S : Finset ℕ, (∀ d ∈ S, d ≠ 0) → ∑ d ∈ S, rankinMass ε d ≤ C := by
  classical
  let C := ∏' p : Nat.Primes, ∑' k : ℕ, rankinMass ε ((p : ℕ)^k)
  have hlarge (p : Nat.Primes) : 1 ≤ ∑' k : ℕ, rankinMass ε ((p : ℕ)^k) := by
    have h := (summable_prime_rankinMass p.property ε hε).le_tsum 0 (fun _ _ ↦ rankinMass_nonnegative ..)
    simpa [rankinMass_one] using h
  have hfinite (s : Finset Nat.Primes) :
      ∏ p ∈ s, (∑' k : ℕ, rankinMass ε ((p : ℕ)^k)) ≤ C := by
    have hm : Multipliable (fun p : Nat.Primes ↦ ∑' k : ℕ, rankinMass ε ((p : ℕ)^k)) := by
      rw [rankinMass_prime_euler_eq ε hε]
      exact multipliable_mass_euler_factors ε hε
    apply ge_of_tendsto hm.hasProd
    apply Filter.eventually_atTop.2
    exact ⟨s, fun t hst ↦ Finset.prod_le_prod_of_subset_of_one_le hst
      (fun p _ ↦ zero_le_one.trans (hlarge p)) (fun p _ _ ↦ hlarge p)⟩
  have hc : 1 ≤ C := by simpa using hfinite ∅
  refine ⟨C, by linarith, fun S hS ↦ ?_⟩
  let P := S.biUnion Nat.primeFactors
  have hfact (d : ℕ) (hd : d ∈ S) : d ∈ Nat.factoredNumbers P :=
    Nat.mem_factoredNumbers_of_primeFactors_subset (hS d hd)
      (fun p hp ↦ Finset.mem_biUnion.mpr ⟨d, hd, hp⟩)
  have hpower {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ ↦ ‖rankinMass ε (p^k)‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (rankinMass_nonnegative ..)] using summable_prime_rankinMass hp ε hε
  obtain ⟨_, hsum⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (rankinMass_one ε) (rankinMass_mul ε) hpower P
  calc
    _ = ∑ d ∈ S.subtype (· ∈ Nat.factoredNumbers P), rankinMass ε d :=
      (Finset.sum_subtype_of_mem _ hfact).symm
    _ ≤ ∑' d : Nat.factoredNumbers P, rankinMass ε d :=
      hsum.summable.sum_le_tsum _ (fun _ _ ↦ rankinMass_nonnegative ..)
    _ = _ := hsum.tsum_eq
    _ = ∏ p ∈ P.subtype Nat.Prime, ∑' k : ℕ, rankinMass ε ((p : ℕ)^k) :=
      (Finset.prod_subtype_eq_prod_filter ..).symm
    _ ≤ _ := hfinite _

/-- The sum and product in the proof of Lemma 4.1 agree, with their
actual local terms and with the d=0 term set to zero. -/
theorem rankinMass_eulerProduct (ε : ℝ) (hε : 0 < ε) :
    Summable (rankinMass ε) ∧
    ∑' d : ℕ, rankinMass ε d = ∏' p : Nat.Primes, (1 + ∑' k : ℕ, localMassTerm ε p k) := by
  have hz : rankinMass ε 0 = 0 := by simp [rankinMass]
  obtain ⟨C, _, hsum⟩ := rankinMass_sum_bound ε hε
  have hs : Summable (rankinMass ε) := by
    apply summable_of_sum_le (c := C) (rankinMass_nonnegative ε)
    intro u
    by_cases hu : 0 ∈ u
    · rw [← Finset.sum_erase_add _ _ hu, hz, add_zero]
      exact hsum _ (fun _ h ↦ (Finset.mem_erase.mp h).1)
    · exact hsum _ (fun d hd ↦ by rintro rfl; exact hu hd)
  refine ⟨hs, ?_⟩
  rw [← rankinMass_prime_euler_eq ε hε]
  exact (EulerProduct.eulerProduct_tprod (rankinMass_one ε) (rankinMass_mul ε) hs.norm hz).symm

/-- Lemma 4.1, uniformly over all finite subsets of the support in (21). -/
theorem arithmetic_mass_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, 1 ≤ R → ∀ S : Finset ℕ,
      (∀ d ∈ S, d ≠ 0 ∧ R⁻¹ ≤ coefficient d) →
      ∑ d ∈ S, coefficient d * (∑ f ∈ d.divisors,
        |(ArithmeticFunction.moebius (d / f) : ℝ)| * f) ≤ C * R ^ (3+ε) := by
  obtain ⟨hseries, heuler⟩ := rankinMass_eulerProduct ε hε
  let C := ∏' p : Nat.Primes, (1 + ∑' k : ℕ, localMassTerm ε p k)
  have hC : 0 < C := by
    have h := hseries.le_tsum 1 (fun _ _ ↦ rankinMass_nonnegative ..)
    rw [rankinMass_one, heuler] at h
    exact zero_lt_one.trans_le h
  refine ⟨C, hC, fun R hR S hs ↦ ?_⟩
  have hR₀ : 0 < R := by linarith
  calc
    _ ≤ ∑ d ∈ S, R ^ (3+ε) * rankinMass ε d := by
      apply Finset.sum_le_sum
      intro d hd
      have hcoef := (coefficient_bounds (hs d hd).1).1
      have hRb : 1 ≤ R * coefficient d := by
        have := mul_le_mul_of_nonneg_left (hs d hd).2 hR₀.le
        simpa [hR₀.ne'] using this
      have hb : coefficient d ≤ R ^ (3+ε) * coefficient d ^ (4+ε) := by
        calc
          _ ≤ coefficient d * (R * coefficient d) ^ (3+ε) := by
            simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hRb (by linarith : 0 ≤ 3+ε)) hcoef.le
          _ = _ := by
            rw [Real.mul_rpow hR₀.le hcoef.le, show (4+ε) = 1+(3+ε) by ring,
              Real.rpow_add hcoef 1 (3+ε), Real.rpow_one]
            ring
      rw [rankinMass, moebiusCost_apply, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ = R ^ (3+ε) * ∑ d ∈ S, rankinMass ε d := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left ((hseries.sum_le_tsum S
        (fun _ _ ↦ rankinMass_nonnegative ..)).trans_eq heuler) (by positivity)

/-- The finite sum of equation (30); the cutoff at R³ is exact by (20). -/
def arithmeticMass (R : ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 ⌊R ^ 3⌋₊).filter (fun d ↦ R⁻¹ ≤ coefficient d),
    coefficient d * ∑ f ∈ d.divisors, |(ArithmeticFunction.moebius (d / f) : ℝ)| * f

/-- Lemma 4.1 in the notation of (30)–(31). -/
theorem arithmeticMass_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, 1 ≤ R → arithmeticMass R ≤ C * R ^ (3+ε) := by
  obtain ⟨C, hC, h⟩ := arithmetic_mass_bound ε hε
  refine ⟨C, hC, fun R hR ↦ h R hR _ ?_⟩
  intro d hd
  obtain ⟨hrange, hb⟩ := Finset.mem_filter.mp hd
  exact ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hrange).1, hb⟩

end

end LottTheorems.Cubes

