import Squares.LowerBound
import Mathlib.Probability.Distributions.Poisson
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Compound Poisson probability laws on rational displacements
The expectation identities are proved for actual probability mass functions.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Squares.CompoundPoisson

lemma integrable_bounded {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℂ) (C : ℝ)
    (hC : ∀ a, ‖f a‖ ≤ C) : Integrable f p.toMeasure := by
  exact (integrable_const C).mono' (measurable_of_countable f).aestronglyMeasurable
    (Eventually.of_forall hC)

lemma toMeasure_bind_eq_sum {α β : Type*} [MeasurableSpace β]
    (p : PMF α) (q : α → PMF β) :
    (p.bind q).toMeasure = Measure.sum (fun a => p a • (q a).toMeasure) := by
  ext s hs
  rw [PMF.toMeasure_bind_apply _ _ _ hs, Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, smul_eq_mul]

/-- Expectation of a countable mixture, justified by bounded integrability. -/
theorem integral_bind_tsum {α β : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF α) (q : α → PMF β)
    (f : β → ℂ) (C : ℝ) (hf : ∀ b, ‖f b‖ ≤ C) :
    (∫ b, f b ∂(p.bind q).toMeasure) =
      ∑' a, (p a).toReal • (∫ b, f b ∂(q a).toMeasure) := by
  have hi := integrable_bounded (p.bind q) f C hf
  rw [toMeasure_bind_eq_sum] at hi ⊢
  rw [integral_sum_measure hi]
  simp_rw [integral_smul_measure]

/-- The iterated-expectation form of the mixture identity. -/
theorem integral_bind {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF α) (q : α → PMF β)
    (f : β → ℂ) (C : ℝ) (hf : ∀ b, ‖f b‖ ≤ C) :
    (∫ b, f b ∂(p.bind q).toMeasure) =
      ∫ a, (∫ b, f b ∂(q a).toMeasure) ∂p.toMeasure := by
  rw [integral_bind_tsum p q f C hf]
  symm
  apply PMF.integral_eq_tsum
  apply integrable_bounded p _ C
  intro a
  simpa using norm_integral_le_of_norm_le_const (μ := (q a).toMeasure)
    (Eventually.of_forall hf)

lemma integral_map {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF α) (g : α → β) (f : β → ℂ) :
    (∫ b, f b ∂(p.map g).toMeasure) = ∫ a, f (g a) ∂p.toMeasure := by
  rw [← PMF.toMeasure_map g p (measurable_of_countable g)]
  exact MeasureTheory.integral_map (measurable_of_countable g).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable

def convolution (p q : PMF ℚ) : PMF ℚ := p.bind fun a => q.map (fun b => a + b)

def moment (p : PMF ℚ) (χ : ℚ → ℂ) : ℂ := ∫ a, χ a ∂p.toMeasure

@[simp] lemma moment_pure (a : ℚ) (χ : ℚ → ℂ) : moment (PMF.pure a) χ = χ a := by
  simp [moment, PMF.toMeasure_pure]

lemma moment_convolution (p q : PMF ℚ) (χ : ℚ → ℂ)
    (hχ : ∀ a, ‖χ a‖ ≤ 1) (hadd : ∀ a b, χ (a + b) = χ a * χ b) :
    moment (convolution p q) χ = moment p χ * moment q χ := by
  unfold convolution moment
  rw [integral_bind p _ χ 1 hχ]
  simp_rw [integral_map, hadd, integral_const_mul]
  rw [integral_mul_const]

/-- The distribution after exactly n independent jumps. -/
def walk (p : PMF ℚ) : ℕ → PMF ℚ
  | 0 => PMF.pure 0
  | n + 1 => convolution (walk p n) p

lemma moment_walk (p : PMF ℚ) (χ : ℚ → ℂ)
    (hχ : ∀ a, ‖χ a‖ ≤ 1) (hzero : χ 0 = 1)
    (hadd : ∀ a b, χ (a + b) = χ a * χ b) (n : ℕ) :
    moment (walk p n) χ = moment p χ ^ n := by
  induction n with
  | zero => simp [walk, hzero]
  | succ n hn => rw [walk, moment_convolution _ _ χ hχ hadd, hn, pow_succ]

/-- First draw a Poisson number of jumps, then perform that many independent jumps. -/
def law (s : ℝ≥0) (p : PMF ℚ) : PMF ℚ :=
  (ProbabilityTheory.poissonPMF s).bind (walk p)

lemma poisson_toReal (s : ℝ≥0) (n : ℕ) :
    (ProbabilityTheory.poissonPMF s n).toReal =
      Real.exp (-(s : ℝ)) * (s : ℝ) ^ n / (Nat.factorial n : ℝ) := by
  change (ENNReal.ofReal _).toReal = _
  rw [ENNReal.toReal_ofReal ProbabilityTheory.poissonPMFReal_nonneg]
  rfl

/-- The Fourier moment of the actual compound Poisson law. -/
theorem moment_law (s : ℝ≥0) (p : PMF ℚ) (χ : ℚ → ℂ)
    (hχ : ∀ a, ‖χ a‖ ≤ 1) (hzero : χ 0 = 1)
    (hadd : ∀ a b, χ (a + b) = χ a * χ b) :
    moment (law s p) χ = Complex.exp ((s : ℂ) * (moment p χ - 1)) := by
  change (∫ b, χ b ∂((ProbabilityTheory.poissonPMF s).bind (walk p)).toMeasure) = _
  rw [integral_bind_tsum _ _ χ 1 hχ]
  have hm (n : ℕ) : (∫ b, χ b ∂(walk p n).toMeasure) = moment p χ ^ n :=
    moment_walk p χ hχ hzero hadd n
  simp_rw [hm, poisson_toReal, Complex.real_smul]
  have h := (Squares.LowerBound.poisson_fourier_series_hasSum (s : ℂ) (moment p χ)).tsum_eq
  convert h using 1
  · congr 1
    funext n
    push_cast
    rfl
  · congr 1
    ring

/-- The zero-jump event produces an atom at zero of mass at least exp(-s). -/
theorem zero_atom (s : ℝ≥0) (p : PMF ℚ) :
    Real.exp (-(s : ℝ)) ≤ (law s p 0).toReal := by
  have h : ProbabilityTheory.poissonPMF s 0 ≤ law s p 0 := by
    unfold law
    rw [PMF.bind_apply]
    have hh := ENNReal.le_tsum (f := fun n => ProbabilityTheory.poissonPMF s n * walk p n 0) 0
    simpa [walk] using hh
  have hh := ENNReal.toReal_mono ((law s p).apply_ne_top 0) h
  simpa [poisson_toReal] using hh

/-- Adding two independent displacements preserves the joint zero event. -/
theorem convolution_zero_atom (p q : PMF ℚ) :
    (p 0).toReal * (q 0).toReal ≤ (convolution p q 0).toReal := by
  have h : p 0 * q 0 ≤ convolution p q 0 := by
    unfold convolution
    rw [PMF.bind_apply]
    have hh := ENNReal.le_tsum
      (f := fun a => p a * (q.map (fun b => a + b)) 0) 0
    have hid : q.map (fun b : ℚ => b) = q := PMF.map_id q
    simpa only [zero_add, hid] using hh
  have hh := ENNReal.toReal_mono ((convolution p q).apply_ne_top 0) h
  simpa only [ENNReal.toReal_mul] using hh

/-- The distribution of the sum of finitely many independent displacements. -/
def sumLaws : List (PMF ℚ) → PMF ℚ
  | [] => PMF.pure 0
  | p :: ps => convolution p (sumLaws ps)

theorem moment_sumLaws (ps : List (PMF ℚ)) (χ : ℚ → ℂ)
    (hχ : ∀ a, ‖χ a‖ ≤ 1) (hzero : χ 0 = 1)
    (hadd : ∀ a b, χ (a + b) = χ a * χ b) :
    moment (sumLaws ps) χ = (ps.map (fun p => moment p χ)).prod := by
  induction ps with
  | nil => simp [sumLaws, hzero]
  | cons p ps ih =>
      simp only [sumLaws, moment_convolution p (sumLaws ps) χ hχ hadd,
        ih, List.map_cons, List.prod_cons]

/-- Independent local Fourier exponentials combine by adding their rates. -/
theorem moment_sumLaws_exp {ι : Type*} (L : List ι) (p : ι → PMF ℚ)
    (c : ι → ℂ) (χ : ℚ → ℂ)
    (hχ : ∀ a, ‖χ a‖ ≤ 1) (hzero : χ 0 = 1)
    (hadd : ∀ a b, χ (a + b) = χ a * χ b)
    (hm : ∀ i ∈ L, moment (p i) χ = Complex.exp (c i)) :
    moment (sumLaws (L.map p)) χ = Complex.exp ((L.map c).sum) := by
  induction L with
  | nil => simp [sumLaws, hzero]
  | cons i L ih =>
      simp only [List.map_cons, sumLaws, List.sum_cons]
      rw [moment_convolution _ _ χ hχ hadd, hm i (by simp),
        ih (fun j hj => hm j (by simp [hj])), Complex.exp_add]

/-- The all-zero event in a finite collection of Poisson walks. -/
theorem sumLaws_zero_atom_exp (ps : List (PMF ℚ)) (s : ℝ)
    (hps : ∀ p ∈ ps, Real.exp (-s) ≤ (p 0).toReal) :
    Real.exp (-s * (ps.length : ℝ)) ≤ (sumLaws ps 0).toReal := by
  induction ps with
  | nil => simp [sumLaws]
  | cons p ps ih =>
      have hp := hps p (by simp)
      have ht := ih (fun q hq => hps q (by simp [hq]))
      calc
        Real.exp (-s * ((p :: ps).length : ℝ)) =
            Real.exp (-s) * Real.exp (-s * (ps.length : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring
        _ ≤ (p 0).toReal * (sumLaws ps 0).toReal :=
          mul_le_mul hp ht (Real.exp_pos _).le ENNReal.toReal_nonneg
        _ ≤ (sumLaws (p :: ps) 0).toReal := convolution_zero_atom p (sumLaws ps)

/-- A nonnegative integrable function dominates the contribution of any one atom. -/
theorem atom_le_integral (p : PMF ℚ) (f : ℚ → ℝ)
    (hf : Integrable f p.toMeasure) (hpos : ∀ x, 0 ≤ f x) (hzero : f 0 = 1) :
    (p 0).toReal ≤ ∫ x, f x ∂p.toMeasure := by
  have h := setIntegral_le_integral (s := ({0} : Set ℚ)) hf (Eventually.of_forall hpos)
  rw [integral_singleton, hzero, smul_eq_mul, mul_one] at h
  simpa only [measureReal_def, PMF.toMeasure_apply_singleton p 0 (measurableSet_singleton 0)] using h

end Squares.CompoundPoisson
