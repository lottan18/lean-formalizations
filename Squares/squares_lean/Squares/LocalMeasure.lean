import Squares.LowerBound
import Squares.CompoundPoisson
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Probability.Distributions.Geometric

/-!
# Positive prime-level distributions for the lower bound

The construction uses the actual quadratic character and standard additive
character on `ZMod p`. It avoids the unnecessary choice of sign in the exact
quadratic Gauss-sum evaluation: if `G = i g`, the coefficient is normalized by
`g`, whose absolute value is `√p`.
-/

open scoped BigOperators
open MeasureTheory

namespace Squares.LocalMeasure

noncomputable def quadraticCharacter (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (algebraMap ℤ ℂ)

@[simp] theorem quadraticCharacter_apply (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    quadraticCharacter p a = (quadraticChar (ZMod p) a : ℂ) := by
  simp [quadraticCharacter]

theorem characteristic_ne_two (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

theorem quadraticCharacter_neg_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    quadraticCharacter p (-1) = -1 := by
  rw [quadraticCharacter_apply, quadraticChar_neg_one (characteristic_ne_two p hp),
    ZMod.card, ZMod.χ₄_nat_three_mod_four hp]
  norm_num

theorem quadraticCharacter_ne_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    quadraticCharacter p ≠ 1 := by
  apply MulChar.ne_one_iff.mpr
  refine ⟨(-1 : (ZMod p)ˣ), ?_⟩
  simpa using (show quadraticCharacter p (-1) ≠ 1 by
    rw [quadraticCharacter_neg_one p hp]
    norm_num)

noncomputable def primeGauss (p : ℕ) [Fact p.Prime] : ℂ :=
  gaussSum (quadraticCharacter p) ZMod.stdAddChar

theorem primeGauss_sq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    primeGauss p ^ 2 = -(p : ℂ) := by
  have h := gaussSum_sq (quadraticCharacter_ne_one p hp)
    ((quadraticChar_isQuadratic (ZMod p)).comp (algebraMap ℤ ℂ))
    (ZMod.isPrimitive_stdAddChar p)
  simpa only [primeGauss, quadraticCharacter_neg_one p hp, ZMod.card, neg_one_mul] using h

/-- A negative real square forces a complex number to be purely imaginary,
and identifies the square of its imaginary part. -/
theorem re_zero_im_sq_of_square_negative (z : ℂ) (p : ℝ) (hp : 0 < p)
    (hz : z ^ 2 = -(p : ℂ)) : z.re = 0 ∧ z.im ^ 2 = p := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero] at hre him
  have hprod : z.re * z.im = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with hzero | hzero
  · constructor
    · exact hzero
    · nlinarith
  · exfalso
    nlinarith [sq_nonneg z.re]

theorem primeGauss_re (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    (primeGauss p).re = 0 := by
  exact (re_zero_im_sq_of_square_negative (primeGauss p) p
    (by exact_mod_cast (Fact.out : p.Prime).pos)
    (by exact_mod_cast primeGauss_sq p hp)).1

theorem primeGauss_im_sq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    (primeGauss p).im ^ 2 = (p : ℝ) := by
  exact (re_zero_im_sq_of_square_negative (primeGauss p) p
    (by exact_mod_cast (Fact.out : p.Prime).pos)
    (by exact_mod_cast primeGauss_sq p hp)).2

theorem primeGauss_im_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    (primeGauss p).im ≠ 0 := by
  have h := primeGauss_im_sq p hp
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro hz
  rw [hz, zero_pow (by decide : 2 ≠ 0)] at h
  linarith

theorem abs_primeGauss_im (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    |(primeGauss p).im| = Real.sqrt p := by
  have hsq := primeGauss_im_sq p hp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hsqrt := Real.sq_sqrt hp0
  have habs := sq_abs (primeGauss p).im
  nlinarith [abs_nonneg (primeGauss p).im, Real.sqrt_nonneg (p : ℝ)]

theorem quadratic_character_abs_le_one (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    |(quadraticChar (ZMod p) a : ℝ)| ≤ 1 := by
  rcases quadraticChar_isQuadratic (ZMod p) a with h | h | h <;> simp [h]

theorem real_quadratic_character_sum (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℝ) = 0 := by
  exact_mod_cast quadraticChar_sum_zero (characteristic_ne_two p hp)

/-- Actual prime-level weights. The Gauss-sum sign is absorbed in the
normalizing denominator. -/
noncomputable def primeWeight (p : ℕ) [Fact p.Prime] (u : ℝ) (a : ZMod p) : ℝ :=
  1 / p + (u / (primeGauss p).im) * (quadraticChar (ZMod p) a : ℝ)

theorem primeWeight_nonneg (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) (a : ZMod p) :
    0 ≤ primeWeight p u a := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsqrt : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  have hc : |u / (primeGauss p).im| ≤ 1 / (p : ℝ) := by
    rw [abs_div, abs_primeGauss_im p hp]
    calc
      |u| / Real.sqrt p ≤ (1 / Real.sqrt p) / Real.sqrt p :=
        div_le_div_of_nonneg_right hu (le_of_lt hsqrt)
      _ = 1 / (p : ℝ) := by
        rw [div_div, Real.mul_self_sqrt (le_of_lt hp0)]
  have habs : |(u / (primeGauss p).im) * (quadraticChar (ZMod p) a : ℝ)| ≤
      1 / (p : ℝ) := by
    rw [abs_mul]
    calc
      _ ≤ |u / (primeGauss p).im| * 1 :=
        mul_le_mul_of_nonneg_left (quadratic_character_abs_le_one p a) (abs_nonneg _)
      _ ≤ 1 / (p : ℝ) := by simpa using hc
  have hlo := (abs_le.mp habs).1
  unfold primeWeight
  linarith

theorem primeWeight_sum (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (u : ℝ) :
    ∑ a : ZMod p, primeWeight p u a = 1 := by
  apply Squares.LowerBound.local_weights_sum_one Finset.univ (p : ℝ)
    (u / (primeGauss p).im) (fun a : ZMod p => (quadraticChar (ZMod p) a : ℝ))
  · exact_mod_cast (Fact.out : p.Prime).ne_zero
  · simp
  · exact real_quadratic_character_sum p hp

theorem uniform_square_moment_zero (p : ℕ) [Fact p.Prime]
    (r : ZMod p) (hr : r ≠ 0) :
    ∑ a : ZMod p, ZMod.stdAddChar (a * r ^ 2) = 0 := by
  simpa only [AddChar.mulShift_apply, mul_comm] using
    AddChar.sum_eq_zero_of_ne_one ((ZMod.isPrimitive_stdAddChar p) (pow_ne_zero 2 hr))

theorem quadratic_square_twist (p : ℕ) [Fact p.Prime]
    (r : ZMod p) (hr : r ≠ 0) :
    ∑ a : ZMod p, quadraticCharacter p a * ZMod.stdAddChar (a * r ^ 2) =
      primeGauss p := by
  let v : (ZMod p)ˣ := Units.mk0 (r ^ 2) (pow_ne_zero 2 hr)
  have hv : quadraticCharacter p (v : ZMod p) = 1 := by
    simp only [v, Units.val_mk0, quadraticCharacter_apply, quadraticChar_sq_one' hr,
      Int.cast_one]
  have h := gaussSum_mulShift (quadraticCharacter p) ZMod.stdAddChar v
  rw [hv, one_mul] at h
  simpa only [gaussSum, AddChar.mulShift_apply, v, Units.val_mk0, primeGauss,
    mul_comm] using h

/-- The prime-level square Fourier moment is the prescribed imaginary
value, for every nonzero square multiplier. -/
theorem primeWeight_square_moment (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (u : ℝ) (r : ZMod p) (hr : r ≠ 0) :
    ∑ a : ZMod p, (primeWeight p u a : ℂ) * ZMod.stdAddChar (a * r ^ 2) =
      (u : ℂ) * Complex.I := by
  have hsplit : (∑ a : ZMod p, (primeWeight p u a : ℂ) * ZMod.stdAddChar (a * r ^ 2)) =
      (1 / (p : ℂ)) * (∑ a : ZMod p, ZMod.stdAddChar (a * r ^ 2)) +
      ((u / (primeGauss p).im : ℝ) : ℂ) *
        (∑ a : ZMod p, quadraticCharacter p a * ZMod.stdAddChar (a * r ^ 2)) := by
    simp only [primeWeight, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_intCast,
      quadraticCharacter_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hsplit, uniform_square_moment_zero p r hr, mul_zero, zero_add,
    quadratic_square_twist p r hr]
  have hG : primeGauss p = ((primeGauss p).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [primeGauss_re p hp]
  rw [hG, Complex.ofReal_div]
  have hne : ((primeGauss p).im : ℂ) ≠ 0 := by
    exact_mod_cast primeGauss_im_ne_zero p hp
  field_simp [hne]
  ring

/-- The prime-level weights are a genuine probability mass function. -/
noncomputable def primePMF (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) : PMF (ZMod p) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (primeWeight p u a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => primeWeight_nonneg p hp u hu a),
      primeWeight_sum p hp u, ENNReal.ofReal_one])

theorem primePMF_toReal (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) (a : ZMod p) :
    (primePMF p hp u hu a).toReal = primeWeight p u a := by
  exact ENNReal.toReal_ofReal (primeWeight_nonneg p hp u hu a)

/-- Unconditional existence of the finite probability distribution needed
at the base prime. -/
theorem exists_prime_probability (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) :
    ∃ μ : PMF (ZMod p), ∀ r : ZMod p, r ≠ 0 →
      (∑ a : ZMod p, ((μ a).toReal : ℂ) * ZMod.stdAddChar (a * r ^ 2)) =
        (u : ℂ) * Complex.I := by
  refine ⟨primePMF p hp u hu, ?_⟩
  intro r hr
  simp_rw [primePMF_toReal]
  exact primeWeight_square_moment p hp u r hr

/-- The Fourier character on rational displacements. Measures on `ℚ`
can be pushed to the circle, but the real polynomial can already be
integrated on `ℚ`, so no quotient construction is needed. -/
noncomputable def rationalPhase (k : ℕ) (x : ℚ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

theorem rationalPhase_add (k : ℕ) (x y : ℚ) :
    rationalPhase k (x + y) = rationalPhase k x * rationalPhase k y := by
  unfold rationalPhase
  rw [Rat.cast_add, ← Complex.exp_add]
  congr 1
  ring

@[simp] theorem rationalPhase_zero (k : ℕ) : rationalPhase k 0 = 1 := by
  simp [rationalPhase]

@[simp] theorem rationalPhase_norm (k : ℕ) (x : ℚ) : ‖rationalPhase k x‖ = 1 := by
  simp [rationalPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem rationalPhase_nat_div (k a m : ℕ) [NeZero m] :
    rationalPhase k ((a : ℚ) / m) =
      ZMod.stdAddChar ((k : ZMod m) * (a : ZMod m)) := by
  have h := ZMod.stdAddChar_coe (N := m) ((k * a : ℕ) : ℤ)
  push_cast at h
  rw [h]
  unfold rationalPhase
  congr 1
  push_cast
  ring

noncomputable def liftPoint (p m : ℕ) (ab : ZMod p × ZMod m) : ℚ :=
  (ab.1.val : ℚ) / (p * m) + (ab.2.val : ℚ) / m

theorem liftPoint_phase_factor (p m : ℕ) [NeZero (p * m)] [NeZero m]
    (k : ℕ) (a : ZMod p) (b : ZMod m) :
    rationalPhase k (liftPoint p m (a, b)) =
      ZMod.stdAddChar ((k : ZMod (p * m)) * (a.val : ZMod (p * m))) *
      ZMod.stdAddChar ((k : ZMod m) * b) := by
  unfold liftPoint
  rw [rationalPhase_add]
  convert congrArg₂ (· * ·) (rationalPhase_nat_div k a.val (p * m))
    (rationalPhase_nat_div k b.val m) using 1 <;> simp

theorem lifted_sample_weight_sum (p m : ℕ) [Fact p.Prime] [NeZero m]
    (hp : p % 4 = 3) (u : ℝ) :
    ∑ ab : ZMod p × ZMod m, primeWeight p u ab.1 / (m : ℝ) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  simp only [mul_div_cancel₀ _ hm]
  exact primeWeight_sum p hp u

noncomputable def liftedSamplePMF (p m : ℕ) [Fact p.Prime] [NeZero m]
    (hp : p % 4 = 3) (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) :
    PMF (ZMod p × ZMod m) :=
  PMF.ofFintype (fun ab => ENNReal.ofReal (primeWeight p u ab.1 / (m : ℝ))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ab _ => div_nonneg
      (primeWeight_nonneg p hp u hu ab.1) (Nat.cast_nonneg m)),
      lifted_sample_weight_sum p m hp u, ENNReal.ofReal_one])

/-- The actual prime-power sample distribution, pushed onto rational
displacements. Put `m=p^(2j)` to obtain the manuscript's `σ_j`. -/
noncomputable def liftedPMF (p m : ℕ) [Fact p.Prime] [NeZero m]
    (hp : p % 4 = 3) (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) : PMF ℚ :=
  (liftedSamplePMF p m hp u hu).map (liftPoint p m)

theorem liftedPMF_integral (p m : ℕ) [Fact p.Prime] [NeZero m]
    (hp : p % 4 = 3) (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) (F : ℚ → ℂ) :
    (∫ x, F x ∂(liftedPMF p m hp u hu).toMeasure) =
      ∑ ab : ZMod p × ZMod m, ((primeWeight p u ab.1 / (m : ℝ) : ℝ) : ℂ) *
        F (liftPoint p m ab) := by
  unfold liftedPMF
  rw [← PMF.toMeasure_map (liftPoint p m) _ (measurable_of_countable _),
    integral_map_of_stronglyMeasurable (measurable_of_countable _)
      (measurable_of_countable F).stronglyMeasurable,
    PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro ab _
  rw [show (liftedSamplePMF p m hp u hu ab).toReal = primeWeight p u ab.1 / (m : ℝ) from
    ENNReal.toReal_ofReal (div_nonneg (primeWeight_nonneg p hp u hu ab.1) (Nat.cast_nonneg m))]
  exact Complex.real_smul

/-- Averaging over the full residue coordinate kills every frequency not
divisible by the lifting modulus. -/
theorem liftedPMF_moment_zero (p m : ℕ) [Fact p.Prime] [NeZero m]
    (hp : p % 4 = 3) (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p)
    (k : ℕ) (hk : ¬m ∣ k) :
    (∫ x, rationalPhase k x ∂(liftedPMF p m hp u hu).toMeasure) = 0 := by
  have hk0 : (k : ZMod m) ≠ 0 := by
    exact mt (ZMod.natCast_zmod_eq_zero_iff_dvd k m).mp hk
  have hsum : (∑ b : ZMod m, ZMod.stdAddChar ((k : ZMod m) * b)) = 0 :=
    AddChar.sum_eq_zero_of_ne_one ((ZMod.isPrimitive_stdAddChar m) hk0)
  rw [liftedPMF_integral, Fintype.sum_prod_type]
  simp_rw [liftPoint_phase_factor, ← mul_assoc, ← Finset.mul_sum, hsum, mul_zero]
  simp

theorem liftPoint_phase_multiple (p m l : ℕ) [NeZero p] [NeZero m]
    (a : ZMod p) (b : ZMod m) :
    rationalPhase (m * l) (liftPoint p m (a, b)) =
      ZMod.stdAddChar ((l : ZMod p) * a) := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hfirst : rationalPhase (m * l) ((a.val : ℚ) / (p * m)) =
      rationalPhase l ((a.val : ℚ) / p) := by
    unfold rationalPhase
    congr 1
    push_cast
    field_simp [hpC, hmC]
    ring
  unfold liftPoint
  rw [rationalPhase_add, hfirst, rationalPhase_nat_div, rationalPhase_nat_div]
  simp

/-- At frequencies divisible by the lifting modulus, the Fourier moment
reduces to the original distribution on `ZMod p`. -/
theorem liftedPMF_moment_multiple (p m : ℕ) [Fact p.Prime] [NeZero m]
    (hp : p % 4 = 3) (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) (l : ℕ) :
    (∫ x, rationalPhase (m * l) x ∂(liftedPMF p m hp u hu).toMeasure) =
      ∑ a : ZMod p, (primeWeight p u a : ℂ) * ZMod.stdAddChar ((l : ZMod p) * a) := by
  rw [liftedPMF_integral, Fintype.sum_prod_type]
  simp_rw [liftPoint_phase_multiple]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_natCast]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  apply Finset.sum_congr rfl
  intro a _
  field_simp [hmC]

/-- The valuation-stratified distribution in the appendix. -/
noncomputable def sigmaPMF (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) (j : ℕ) : PMF ℚ :=
  liftedPMF p (p ^ (2 * j)) hp u hu

theorem sigma_square_moment_of_dvd (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) (j n : ℕ) (hd : p ^ j ∣ n) :
    (∫ x, rationalPhase (n ^ 2) x ∂(sigmaPMF p hp u hu j).toMeasure) =
      ∑ a : ZMod p, (primeWeight p u a : ℂ) *
        ZMod.stdAddChar (((n / p ^ j : ℕ) : ZMod p) ^ 2 * a) := by
  have heq : n = p ^ j * (n / p ^ j) := (Nat.mul_div_cancel' hd).symm
  have hsq : n ^ 2 = p ^ (2 * j) * (n / p ^ j) ^ 2 := by
    conv_lhs => rw [heq]
    rw [mul_pow, ← pow_mul, Nat.mul_comm j 2]
  unfold sigmaPMF
  rw [hsq, liftedPMF_moment_multiple]
  simp only [Nat.cast_pow]

theorem sigma_square_moment_gt (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) (j n : ℕ) (hn : n ≠ 0)
    (hj : padicValNat p n < j) :
    (∫ x, rationalPhase (n ^ 2) x ∂(sigmaPMF p hp u hu j).toMeasure) = 0 := by
  apply liftedPMF_moment_zero
  rw [padicValNat_dvd_iff_le (pow_ne_zero 2 hn), padicValNat.pow 2 hn]
  omega

theorem sigma_square_moment_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) (n : ℕ) (hn : n ≠ 0) :
    (∫ x, rationalPhase (n ^ 2) x ∂(sigmaPMF p hp u hu (padicValNat p n)).toMeasure) =
      (u : ℂ) * Complex.I := by
  have hd : p ^ padicValNat p n ∣ n := pow_padicValNat_dvd
  rw [sigma_square_moment_of_dvd p hp u hu _ n hd]
  have hr : n / p ^ padicValNat p n ≠ 0 := by
    intro h
    have hmul := Nat.mul_div_cancel' hd
    rw [h, mul_zero] at hmul
    exact hn hmul.symm
  have hv : padicValNat p (n / p ^ padicValNat p n) = 0 := by
    rw [padicValNat.div_pow hd, Nat.sub_self]
  have hmod : ((n / p ^ padicValNat p n : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_zmod_eq_zero_iff_dvd, dvd_iff_padicValNat_ne_zero hr, hv]
    simp
  simpa only [mul_comm] using
    primeWeight_square_moment p hp u ((n / p ^ padicValNat p n : ℕ) : ZMod p) hmod

theorem sigma_square_moment_lt (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) (j n : ℕ) (hn : n ≠ 0)
    (hj : j < padicValNat p n) :
    (∫ x, rationalPhase (n ^ 2) x ∂(sigmaPMF p hp u hu j).toMeasure) = 1 := by
  have hd : p ^ j ∣ n := (padicValNat_dvd_iff_le hn).mpr (le_of_lt hj)
  rw [sigma_square_moment_of_dvd p hp u hu j n hd]
  have hr : n / p ^ j ≠ 0 := by
    intro h
    have hmul := Nat.mul_div_cancel' hd
    rw [h, mul_zero] at hmul
    exact hn hmul.symm
  have hv : padicValNat p (n / p ^ j) ≠ 0 := by
    rw [padicValNat.div_pow hd]
    omega
  have hmod : ((n / p ^ j : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_zmod_eq_zero_iff_dvd, dvd_iff_padicValNat_ne_zero hr]
    exact hv
  simp only [hmod, zero_pow (by decide : 2 ≠ 0), zero_mul, AddChar.map_zero_eq_one, mul_one]
  exact_mod_cast primeWeight_sum p hp u

/-- All three valuation cases for the actual rational probability measure. -/
theorem sigma_square_moment (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) (j n : ℕ) (hn : n ≠ 0) :
    (∫ x, rationalPhase (n ^ 2) x ∂(sigmaPMF p hp u hu j).toMeasure) =
      if j < padicValNat p n then 1
      else if j = padicValNat p n then (u : ℂ) * Complex.I else 0 := by
  split_ifs with hlt heq
  · exact sigma_square_moment_lt p hp u hu j n hn hlt
  · subst j
    exact sigma_square_moment_eq p hp u hu n hn
  · exact sigma_square_moment_gt p hp u hu j n hn (by omega)

/-- The dyadic mixing law on valuation levels. -/
noncomputable def dyadicPMF : PMF ℕ :=
  ProbabilityTheory.geometricPMF (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)

theorem dyadicPMF_toReal (j : ℕ) : (dyadicPMF j).toReal = (1 / 2 : ℝ) ^ (j + 1) := by
  change (ENNReal.ofReal ((1 - (1 / 2 : ℝ)) ^ j * (1 / 2))).toReal = _
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num
  rw [pow_succ]

/-- The actual dyadic mixture of all valuation-stratified jump laws. -/
noncomputable def jumpPMF (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) : PMF ℚ :=
  dyadicPMF.bind (sigmaPMF p hp u hu)

theorem dyadic_stratified_moment (k : ℕ) (τ : ℂ) :
    (∑' j : ℕ, (1 / 2 : ℂ) ^ (j + 1) *
      (if j < k then 1 else if j = k then τ else 0)) =
      1 - (1 / 2 : ℂ) ^ k + (1 / 2 : ℂ) ^ (k + 1) * τ := by
  rw [tsum_eq_sum (s := Finset.range (k + 1)) (fun j hj => by
    have h : k < j := by simpa only [Finset.mem_range, not_lt] using hj
    simp [not_lt_of_ge (le_of_lt h), ne_of_gt h])]
  rw [Finset.sum_range_succ]
  have hsum : (∑ j ∈ Finset.range k, (1 / 2 : ℂ) ^ (j + 1) *
      (if j < k then 1 else if j = k then τ else 0)) =
      ∑ j ∈ Finset.range k, (1 / 2 : ℂ) ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.mem_range.mp hj]
  rw [hsum, Squares.LowerBound.dyadic_partial_sum]
  simp

/-- The square Fourier moments of the actual infinite dyadic mixture. -/
theorem jumpPMF_square_moment (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (u : ℝ) (hu : |u| ≤ 1 / Real.sqrt p) (n : ℕ) (hn : n ≠ 0) :
    (∫ x, rationalPhase (n ^ 2) x ∂(jumpPMF p hp u hu).toMeasure) =
      1 - (1 / 2 : ℂ) ^ padicValNat p n +
        (1 / 2 : ℂ) ^ (padicValNat p n + 1) * ((u : ℂ) * Complex.I) := by
  unfold jumpPMF
  rw [Squares.CompoundPoisson.integral_bind_tsum _ _ _ 1 (fun x => by simp)]
  simp_rw [sigma_square_moment p hp u hu _ n hn, dyadicPMF_toReal, Complex.real_smul]
  push_cast
  exact dyadic_stratified_moment (padicValNat p n) ((u : ℂ) * Complex.I)

theorem sector_parameter_bound (p : ℕ) [Fact p.Prime] (w : ℂ) (hw : 0 < w.re)
    (hsector : |w.im| ≤ w.re / (2 * Real.sqrt p)) :
    |-2 * w.im / w.re| ≤ 1 / Real.sqrt p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsqrt : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hsqrt)).mp hsector
  rw [abs_div, abs_mul, abs_of_pos hw]
  norm_num
  apply (div_le_iff₀ hw).mpr
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ hsqrt).mpr
  nlinarith

theorem jumpPMF_sector_moment (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (w : ℂ) (hw : 0 < w.re) (hsector : |w.im| ≤ w.re / (2 * Real.sqrt p))
    (n : ℕ) (hn : n ≠ 0) :
    (∫ x, rationalPhase (n ^ 2) x ∂(jumpPMF p hp (-2 * w.im / w.re)
      (sector_parameter_bound p w hw hsector)).toMeasure) =
      1 - (1 / 2 : ℂ) ^ padicValNat p n * (w / (w.re : ℂ)) := by
  rw [jumpPMF_square_moment p hp _ _ n hn]
  have h := Squares.LowerBound.local_mixture_moment (padicValNat p n) w.re w.im (ne_of_gt hw)
  rw [Squares.LowerBound.dyadic_partial_sum, Complex.re_add_im] at h
  convert h using 1
  push_cast
  ring

/-- The local compound Poisson distribution for a complex sector parameter. -/
noncomputable def localLaw (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (w : ℂ) (hw : 0 < w.re) (hsector : |w.im| ≤ w.re / (2 * Real.sqrt p)) : PMF ℚ :=
  Squares.CompoundPoisson.law ⟨w.re, le_of_lt hw⟩
    (jumpPMF p hp (-2 * w.im / w.re) (sector_parameter_bound p w hw hsector))

/-- The full local square Fourier identity, for every positive integer n. -/
theorem localLaw_square_moment (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (w : ℂ) (hw : 0 < w.re) (hsector : |w.im| ≤ w.re / (2 * Real.sqrt p))
    (n : ℕ) (hn : n ≠ 0) :
    (∫ x, rationalPhase (n ^ 2) x ∂(localLaw p hp w hw hsector).toMeasure) =
      Complex.exp (-(1 / 2 : ℂ) ^ padicValNat p n * w) := by
  change Squares.CompoundPoisson.moment _ (rationalPhase (n ^ 2)) = _
  unfold localLaw
  rw [Squares.CompoundPoisson.moment_law _ _ _ (fun x => by simp)
    (rationalPhase_zero _) (rationalPhase_add _)]
  change Complex.exp ((w.re : ℂ) *
    ((∫ x, rationalPhase (n ^ 2) x ∂(jumpPMF p hp (-2 * w.im / w.re)
      (sector_parameter_bound p w hw hsector)).toMeasure) - 1)) = _
  rw [jumpPMF_sector_moment p hp w hw hsector n hn]
  congr 1
  have hne : (w.re : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hw
  field_simp [hne]
  ring

theorem localLaw_zero_atom (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (w : ℂ) (hw : 0 < w.re) (hsector : |w.im| ≤ w.re / (2 * Real.sqrt p)) :
    Real.exp (-w.re) ≤ (localLaw p hp w hw hsector 0).toReal := by
  unfold localLaw
  exact Squares.CompoundPoisson.zero_atom ⟨w.re, le_of_lt hw⟩
    (jumpPMF p hp (-2 * w.im / w.re) (sector_parameter_bound p w hw hsector))

/-- A fully constructed probability distribution with the local moments
and zero atom asserted in the appendix. Rational displacements are viewed
as real arguments of the trigonometric polynomial. -/
theorem exists_local_probability (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (w : ℂ) (hw : 0 < w.re) (hsector : |w.im| ≤ w.re / (2 * Real.sqrt p)) :
    ∃ μ : PMF ℚ, Real.exp (-w.re) ≤ (μ 0).toReal ∧
      ∀ n : ℕ, n ≠ 0 →
        (∫ x, rationalPhase (n ^ 2) x ∂μ.toMeasure) =
          Complex.exp (-(1 / 2 : ℂ) ^ padicValNat p n * w) := by
  refine ⟨localLaw p hp w hw hsector, localLaw_zero_atom p hp w hw hsector, ?_⟩
  intro n hn
  exact localLaw_square_moment p hp w hw hsector n hn

end Squares.LocalMeasure
