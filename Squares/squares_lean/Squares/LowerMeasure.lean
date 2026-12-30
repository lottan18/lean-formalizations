import Squares.LocalMeasure
import Squares.LowerAnalytic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Global lower-bound measures and their action on actual witnesses -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Squares.LowerMeasure

def primeRate (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ S, (1 / 2 : ℝ) ^ padicValNat p n

theorem sector_parameter_mono {p y : ℝ} (hp : 0 < p) (hpy : p ≤ y)
    {w : ℂ} (hw : 0 < w.re) (hsector : |w.im| ≤ w.re / (2 * Real.sqrt y)) :
    |w.im| ≤ w.re / (2 * Real.sqrt p) := by
  exact hsector.trans (div_le_div_of_nonneg_left hw.le (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpy) (by norm_num)))

/-- Independent local laws for a finite set of primes give the required
global Fourier moments and the all-zero atom. -/
theorem exists_global_probability (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hmod : ∀ p ∈ S, p % 4 = 3)
    (y : ℝ) (hbound : ∀ p ∈ S, (p : ℝ) ≤ y)
    (w : ℂ) (hw : 0 < w.re) (hsector : |w.im| ≤ w.re / (2 * Real.sqrt y)) :
    ∃ μ : PMF ℚ, Real.exp (-w.re * (S.card : ℝ)) ≤ (μ 0).toReal ∧
      ∀ n : ℕ, n ≠ 0 →
        (∫ x, LocalMeasure.rationalPhase (n ^ 2) x ∂μ.toMeasure) =
          Complex.exp (-(primeRate S n : ℂ) * w) := by
  let laws : {p // p ∈ S} → PMF ℚ := fun p => by
    letI : Fact p.val.Prime := ⟨hprime p.val p.property⟩
    exact LocalMeasure.localLaw p.val (hmod p.val p.property) w hw
      (sector_parameter_mono (by exact_mod_cast (hprime p.val p.property).pos)
        (hbound p.val p.property) hw hsector)
  let L := S.attach.toList
  let μ := CompoundPoisson.sumLaws (L.map laws)
  refine ⟨μ, ?_, ?_⟩
  · have h := CompoundPoisson.sumLaws_zero_atom_exp (L.map laws) w.re (by
      intro q hq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      letI : Fact p.val.Prime := ⟨hprime p.val p.property⟩
      exact LocalMeasure.localLaw_zero_atom p.val (hmod p.val p.property) w hw _)
    simpa only [List.length_map, L, Finset.length_toList, Finset.card_attach] using h
  · intro n hn
    have h := CompoundPoisson.moment_sumLaws_exp L laws
      (fun p => -((1 / 2 : ℂ) ^ padicValNat p.val n) * w)
      (LocalMeasure.rationalPhase (n ^ 2))
      (fun x => by simp) (LocalMeasure.rationalPhase_zero _)
      (LocalMeasure.rationalPhase_add _) (by
        intro p _
        letI : Fact p.val.Prime := ⟨hprime p.val p.property⟩
        exact LocalMeasure.localLaw_square_moment p.val (hmod p.val p.property) w hw _ n hn)
    have hs : (L.map (fun p => -((1 / 2 : ℂ) ^ padicValNat p.val n) * w)).sum =
        -(primeRate S n : ℂ) * w := by
      dsimp [L]
      rw [Finset.sum_map_toList]
      rw [Finset.sum_attach S (fun p : ℕ => -((1 / 2 : ℂ) ^ padicValNat p n) * w)]
      simp only [primeRate, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, Finset.sum_mul, Finset.sum_neg_distrib]
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hs] at h
    exact h

def complexPolynomial (X : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) (x : ℚ) : ℂ :=
  (a₀ : ℂ) + ∑ n ∈ Finset.Icc 1 X, (a n : ℂ) * LocalMeasure.rationalPhase (n ^ 2) x

theorem rationalPhase_square_re (n : ℕ) (x : ℚ) :
    (LocalMeasure.rationalPhase (n ^ 2) x).re =
      Real.cos (2 * Real.pi * (n : ℝ) ^ 2 * (x : ℝ)) := by
  unfold LocalMeasure.rationalPhase
  have hc : ((n ^ 2 : ℕ) : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by norm_cast
  rw [hc, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
    Complex.ratCast_re, Complex.ratCast_im]
  simp

theorem complexPolynomial_re (X : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) (x : ℚ) :
    (complexPolynomial X a₀ a x).re = squarePolynomial X a₀ a (x : ℝ) := by
  simp [complexPolynomial, squarePolynomial, Complex.mul_re, rationalPhase_square_re]

theorem complexPolynomial_integrable (μ : PMF ℚ) (X : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) :
    Integrable (complexPolynomial X a₀ a) μ.toMeasure := by
  apply (integrable_const (a₀ : ℂ)).add
  apply integrable_finset_sum
  intro n _
  exact (CompoundPoisson.integrable_bounded μ (LocalMeasure.rationalPhase (n ^ 2)) 1
    (fun x => by simp)).const_mul (a n : ℂ)

theorem squarePolynomial_integrable (μ : PMF ℚ) (X : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) :
    Integrable (fun x : ℚ => squarePolynomial X a₀ a (x : ℝ)) μ.toMeasure := by
  have h := (complexPolynomial_integrable μ X a₀ a).re
  change Integrable (fun x => (complexPolynomial X a₀ a x).re) μ.toMeasure at h
  simpa only [complexPolynomial_re] using h

/-- The expectation identity for the actual square cosine polynomial. -/
theorem exponentialPolynomial_re_eq_integral (μ : PMF ℚ) (X : ℕ)
    (a₀ : ℝ) (a M : ℕ → ℝ) (w : ℂ)
    (hm : ∀ n ∈ Finset.Icc 1 X,
      (∫ x, LocalMeasure.rationalPhase (n ^ 2) x ∂μ.toMeasure) =
        Complex.exp (-(M n : ℂ) * w)) :
    (LowerAnalytic.exponentialPolynomial (Finset.Icc 1 X) a M a₀ w).re =
      ∫ x, squarePolynomial X a₀ a (x : ℝ) ∂μ.toMeasure := by
  have hi (n : ℕ) : Integrable (fun x => (a n : ℂ) * LocalMeasure.rationalPhase (n ^ 2) x)
      μ.toMeasure :=
    (CompoundPoisson.integrable_bounded μ (LocalMeasure.rationalPhase (n ^ 2)) 1
      (fun x => by simp)).const_mul (a n : ℂ)
  have heq : (∫ x, complexPolynomial X a₀ a x ∂μ.toMeasure) =
      LowerAnalytic.exponentialPolynomial (Finset.Icc 1 X) a M a₀ w := by
    unfold complexPolynomial LowerAnalytic.exponentialPolynomial
    rw [integral_add (integrable_const _) (integrable_finset_sum _ (fun n _ => hi n)),
      integral_finset_sum _ (fun n _ => hi n)]
    simp only [integral_const, measureReal_univ_eq_one, one_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [integral_const_mul, hm n hn]
  have hreal := integral_re (complexPolynomial_integrable μ X a₀ a)
  change (∫ x, (complexPolynomial X a₀ a x).re ∂μ.toMeasure) =
    (∫ x, complexPolynomial X a₀ a x ∂μ.toMeasure).re at hreal
  rw [← heq, ← hreal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (complexPolynomial_re X a₀ a)

theorem witness_exponential_nonnegative {X : ℕ} {a₀ : ℝ} {a : ℕ → ℝ}
    (hP : IsSquareWitness X a₀ a) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hmod : ∀ p ∈ S, p % 4 = 3)
    (y : ℝ) (hbound : ∀ p ∈ S, (p : ℝ) ≤ y)
    (w : ℂ) (hw : 0 < w.re) (hsector : |w.im| ≤ w.re / (2 * Real.sqrt y)) :
    0 ≤ (LowerAnalytic.exponentialPolynomial (Finset.Icc 1 X) a (primeRate S) a₀ w).re := by
  obtain ⟨μ, _, hm⟩ := exists_global_probability S hprime hmod y hbound w hw hsector
  rw [exponentialPolynomial_re_eq_integral μ X a₀ a (primeRate S) w (by
    intro n hn
    exact hm n (by have := (Finset.mem_Icc.mp hn).1; omega))]
  exact integral_nonneg (fun x => hP.1 x)

theorem witness_early_atom {X : ℕ} {a₀ : ℝ} {a : ℕ → ℝ}
    (hP : IsSquareWitness X a₀ a) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hmod : ∀ p ∈ S, p % 4 = 3)
    (y : ℝ) (hbound : ∀ p ∈ S, (p : ℝ) ≤ y) (s : ℝ) (hs : 0 < s) :
    Real.exp (-s * (S.card : ℝ)) ≤ LowerBound.average (Finset.Icc 1 X) a (primeRate S) a₀ s := by
  obtain ⟨μ, hatom, hm⟩ := exists_global_probability S hprime hmod y hbound (s : ℂ)
    hs (by simp; positivity)
  have hid := exponentialPolynomial_re_eq_integral μ X a₀ a (primeRate S) (s : ℂ) (by
    intro n hn
    exact hm n (by have := (Finset.mem_Icc.mp hn).1; omega))
  rw [LowerAnalytic.exponentialPolynomial_real] at hid
  rw [hid]
  exact hatom.trans (CompoundPoisson.atom_le_integral μ
    (fun x : ℚ => squarePolynomial X a₀ a (x : ℝ))
    (squarePolynomial_integrable μ X a₀ a) (fun x => hP.1 x) (by simpa using hP.2))

/-- Factorization supplies the complete valuation budget; no distribution
theorem about primes is used here. -/
theorem valuation_log_budget (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) (n : ℕ) :
    (∑ p ∈ S, (padicValNat p n : ℝ) * Real.log (p : ℝ)) ≤ Real.log (n : ℝ) := by
  let f : ℕ → ℝ := fun p => (n.factorization p : ℝ) * Real.log (p : ℝ)
  have hnneg (p : ℕ) : 0 ≤ f p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  have heq : (∑ p ∈ S, (padicValNat p n : ℝ) * Real.log (p : ℝ)) = ∑ p ∈ S, f p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [f, Nat.factorization_def n (hprime p hp)]
  rw [heq, Real.log_nat_eq_sum_factorization]
  change (∑ p ∈ S, f p) ≤ ∑ p ∈ n.factorization.support, f p
  calc
    (∑ p ∈ S, f p) ≤ ∑ p ∈ S ∪ n.factorization.support, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun p _ _ => hnneg p)
    _ = ∑ p ∈ n.factorization.support, f p := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro p _ hp
      simp only [f, Finsupp.not_mem_support_iff.mp hp, Nat.cast_zero, zero_mul]

theorem primeRate_lower_bound (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (X : ℕ) (hX : 2 ≤ X) (hloglog : 1 ≤ Real.log (Real.log (X : ℝ)))
    (hmass : Real.log (X : ℝ) / Real.log (Real.log (X : ℝ)) ≤
      ∑ p ∈ S, Real.log (p : ℝ)) :
    ∀ n ∈ Finset.Icc 1 X, 1 / Real.log (X : ℝ) ≤ primeRate S n := by
  have hXreal : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hB : 0 < Real.log (Real.log (X : ℝ)) := by linarith
  have hL1 : 1 ≤ Real.log (X : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hL]
  have hne : S.Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hempty, Finset.sum_empty] at hmass
    exact (not_le_of_gt (div_pos hL hB)) hmass
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
  have hbudget : (∑ p ∈ S, (padicValNat p n : ℝ) * Real.log (p : ℝ)) ≤ Real.log (X : ℝ) :=
    (valuation_log_budget S hprime n).trans
      (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnX))
  exact (LowerBound.dyadic_log_bound (Real.log (X : ℝ)) hL1).trans
    (LowerBound.dyadic_rate_lower_bound_of_budget S (fun p => padicValNat p n)
      (fun p => Real.log (p : ℝ)) (Real.log (Real.log (X : ℝ))) (Real.log (X : ℝ))
      hB hne (fun p hp => Real.log_pos (by exact_mod_cast (hprime p hp).one_lt)) hbudget hmass)

theorem card_le_of_prime_bound (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (y : ℝ) (hy : 0 ≤ y) (hbound : ∀ p ∈ S, (p : ℝ) ≤ y) :
    (S.card : ℝ) ≤ y := by
  have hsub : S ⊆ Finset.Icc 1 ⌊y⌋₊ := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(hprime p hp).pos, Nat.le_floor (hbound p hp)⟩
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (by exact_mod_cast hcard : (S.card : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le hy)

/-- With the construction, harmonicity, and valuation budget now proved,
the only remaining substantive input is the explicit prime-mass inequality. -/
theorem witness_lower_bound_from_prime_mass {X : ℕ} {a₀ : ℝ} {a : ℕ → ℝ}
    (hP : IsSquareWitness X a₀ a) (hX : 2 ≤ X)
    (hloglog : 1 ≤ Real.log (Real.log (X : ℝ))) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hmod : ∀ p ∈ S, p % 4 = 3)
    (hbound : ∀ p ∈ S, (p : ℝ) ≤ LowerAnalytic.primeCutoff (X : ℝ))
    (hmass : Real.log (X : ℝ) / Real.log (Real.log (X : ℝ)) ≤
      ∑ p ∈ S, Real.log (p : ℝ)) :
    Real.exp (-LowerAnalytic.lowerConstant *
      Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) ≤ a₀ := by
  have hXreal : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hB : 0 < Real.log (Real.log (X : ℝ)) := by linarith
  have hcut : 0 < LowerAnalytic.primeCutoff (X : ℝ) := by
    unfold LowerAnalytic.primeCutoff
    positivity
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hmass
    exact (not_le_of_gt (div_pos hL hB)) hmass
  have hK : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hKpos : (0 : ℝ) < S.card := by linarith
  apply LowerAnalytic.witness_lower_bound_from_measures hP hX hloglog hK
    (card_le_of_prime_bound S hprime _ hcut.le hbound)
    (primeRate_lower_bound S hprime X hX hloglog hmass)
  · have h := witness_early_atom hP S hprime hmod _ hbound
      (1 / (S.card : ℝ)) (one_div_pos.mpr hKpos)
    have heq : -(1 / (S.card : ℝ)) * (S.card : ℝ) = -1 := by
      field_simp [ne_of_gt hKpos]
    simpa only [heq] using h
  · intro w hw
    obtain ⟨hwpos, hwsector⟩ := LowerAnalytic.sector_wedge hcut hw
    exact witness_exponential_nonnegative hP S hprime hmod _ hbound w hwpos hwsector

end Squares.LowerMeasure
