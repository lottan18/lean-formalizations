import Squares.GaussianExpansion
import Squares.ArithmeticApproximation
import Squares.Witness
import Squares.Dirichlet

/-! # Construction from the actual dilated Gaussian sums -/

noncomputable section
open scoped BigOperators
open Finset

namespace Squares.UpperConstruction

open Squares.Gaussian Squares.GaussianExpansion Squares.GaussAlgebra
open Squares.GaussReduction Squares.ArithmeticApproximation

/-- The absolute constant in the uniform Poisson estimate. -/
def poissonConstant : ℝ := Real.sqrt (2 * (1 + 4 * Real.pi))

/-- A rational approximation expressed directly as an identity of phases. -/
def PhaseIdentity (θ : ℝ) (q a : ℕ) [NeZero q] (η : ℝ) : Prop :=
  ∀ n : ℤ, Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ)^2) =
    ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)^2) *
      Complex.exp (2 * Real.pi * Complex.I * η * (n : ℂ)^2)

lemma character_quadratic_formula {q : ℕ} [NeZero q] (a : ℕ) (n : ℤ) :
    ZMod.stdAddChar ((a : ZMod q)*(n : ZMod q)^2) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ)^2 / (q : ℂ)) := by
  have he : (a : ZMod q)*(n : ZMod q)^2 = ((a*n^2 : ℤ) : ZMod q) := by simp
  rw [he, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

lemma reduced_phase {q : ℕ} [NeZero q] (a v : ℕ) (n : ℤ) :
    ZMod.stdAddChar ((a : ZMod q)*((v : ZMod q)*(n : ZMod q))^2) =
      ZMod.stdAddChar (((a*(v^2 / Nat.gcd (v^2) q) : ℕ) : ZMod (reducedModulus q v)) * (n : ZMod (reducedModulus q v))^2) := by
  let g := Nat.gcd (v^2) q
  let m := reducedModulus q v
  have hg : g ≠ 0 := (reduction_gcd_pos (q := q) v).ne'
  have hq : q = g*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right (v^2) q)).symm
  have hv : v^2 = g*(v^2/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left (v^2) q)).symm
  have he : (a : ZMod q)*((v : ZMod q)*(n : ZMod q))^2 =
      ((a*v^2 : ℕ) : ZMod q)*(n : ZMod q)^2 := by push_cast; ring
  rw [he, character_quadratic_formula, character_quadratic_formula]
  congr 1
  have hqc : (q : ℂ) = (g : ℂ)*(m : ℂ) := by exact_mod_cast hq
  have hvc : (v : ℂ)^2 = (g : ℂ)*((v^2/g : ℕ) : ℂ) := by exact_mod_cast hv
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  push_cast
  change 2 * Real.pi * Complex.I * ((a : ℂ)*(v : ℂ)^2)*(n : ℂ)^2/(q : ℂ) =
    2 * Real.pi * Complex.I * ((a : ℂ)*((v^2/g : ℕ) : ℂ))*(n : ℂ)^2/(m : ℂ)
  rw [hqc, hvc]
  field_simp
  ring

lemma kernel_reduced_phase {q : ℕ} [NeZero q] {θ η : ℝ} {a : ℕ}
    (hphase : PhaseIdentity θ q a η) (H : ℝ) (v : ℕ) (n : ℤ) :
    kernel H θ ((v : ℝ)*n) =
      ZMod.stdAddChar (((a*(v^2 / Nat.gcd (v^2) q) : ℕ) : ZMod (reducedModulus q v)) * (n : ZMod (reducedModulus q v))^2) *
      Complex.exp (-scaledCoefficient H η v*(n : ℂ)^2) := by
  have hp := hphase ((v : ℤ)*n)
  push_cast at hp
  have hs := scaled_kernel_eq H η (v : ℝ) (n : ℝ)
  simp only [Complex.ofReal_intCast] at hs
  rw [← hs]
  unfold kernel
  push_cast
  rw [hp, reduced_phase]
  simp only [Nat.cast_mul]
  ring

lemma amplitude_dilation {H v : ℝ} (hH : 0 < H) (hv : 0 < v) (η : ℝ) :
    (Real.pi / scaledCoefficient H η v : ℂ)^(1/2 : ℂ) =
      (v : ℂ)⁻¹ * oscillatoryIntegral H η := by
  rw [integral_formula hH]
  simpa [scaledCoefficient, mul_comm] using gaussian_amplitude_scale (coefficient_re_pos hH η) hv

/-- The reduced modulus is no larger than the original denominator. -/
lemma reduced_le {q : ℕ} [NeZero q] (v : ℕ) : reducedModulus q v ≤ q :=
  Nat.div_le_self _ _

/-- A uniform estimate for every actual dilated Gaussian, including
nonprimitive quadratic coefficients before reduction. -/
theorem dilated_gaussian_approximation {q : ℕ} [NeZero q] {a v : ℕ}
    (ha : a.Coprime q) (hv : 0 < v) {H θ η : ℝ} (hH : 0 < H)
    (hphase : PhaseIdentity θ q a η) (hqH : (q : ℝ) ≤ H)
    (hη : |η| ≤ 2 / ((q : ℝ)*H)) :
    ‖(∑' n : ℤ, kernel H θ ((v : ℝ)*n)) -
      gaussMean q a v * ((v : ℂ)⁻¹ * oscillatoryIntegral H η)‖ ≤
        poissonConstant * Real.sqrt H := by
  let m := reducedModulus q v
  let a' := a*(v^2/Nat.gcd (v^2) q)
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hmq : (m : ℝ) ≤ q := by exact_mod_cast reduced_le (q := q) v
  have ham : IsUnit (a' : ZMod m) := (ZMod.isUnit_iff_coprime _ _).2 (reduced_coefficient_coprime a v ha)
  have hηm : |η| ≤ 2 / ((m : ℝ)*H) :=
    hη.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos hm hH)
      (mul_le_mul_of_nonneg_right hmq hH.le))
  have ht := primitive_poisson_remainder_uniform (a' : ZMod m) ham hH hvR (hmq.trans hqH) hηm
  have he := quadratic_gaussian_main_and_remainder (a' : ZMod m) (scaledCoefficient_re_pos hH hvR η)
  have hg : gaussMean q a v = quadraticSum (a' : ZMod m)/(m : ℂ) :=
    quadratic_dilation_reduction a v
  simp_rw [kernel_reduced_phase hphase]
  rw [hg, he, amplitude_dilation hH hvR η]
  simpa [poissonConstant] using ht

/-- The untruncated Gaussian combination appearing in the construction. -/
def fullSum (V : ℕ) (b : ℕ → ℝ) (H θ : ℝ) : ℂ :=
  ∑ v ∈ Icc 1 V, ((v : ℝ)*mobiusWeight V b v : ℂ) *
    ∑' n : ℤ, kernel H θ ((v : ℝ)*n)

/-- Its finite cutoff, with zero omitted. -/
def cutSum (V : ℕ) (b : ℕ → ℝ) (H θ N : ℝ) : ℂ :=
  ∑ v ∈ Icc 1 V, ((v : ℝ)*mobiusWeight V b v : ℂ) *
    ∑' n : ℤ, cutoffKernel H θ v N n

def cutoffError (H N : ℝ) : ℝ :=
  1 + Real.exp (-N/(2*H^2)) * (1 + Real.sqrt (2*Real.pi)*H)

def analyticError (V : ℕ) (H N : ℝ) : ℝ :=
  (poissonConstant * Real.sqrt H + cutoffError H N)*(V : ℝ)^2

lemma cutoffError_nonneg {H : ℝ} (hH : 0 ≤ H) (N : ℝ) : 0 ≤ cutoffError H N := by
  unfold cutoffError
  positivity

lemma cutoff_error_uniform {H : ℝ} (hH : 0 < H) (θ N : ℝ) {v : ℕ} (hv : 0 < v) :
    ‖(∑' n : ℤ, kernel H θ ((v : ℝ)*n)) - ∑' n : ℤ, cutoffKernel H θ v N n‖ ≤
      cutoffError H N := by
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  apply (gaussian_cutoff_error hH hvR θ N).trans
  unfold cutoffError
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply add_le_add_left
  have hs : Real.sqrt ((2*Real.pi)*H^2) = Real.sqrt (2*Real.pi)*H := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi), Real.sqrt_sq hH.le]
  rw [← hs]
  apply Real.sqrt_le_sqrt
  rw [div_div_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos hvR)).2
  have hsq : (1 : ℝ) ≤ (v : ℝ)^2 := one_le_pow₀ hv1
  convert mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2*Real.pi*H^2) using 1
  ring

/-- Summing the individual Poisson estimates costs precisely the proved
weighted total variation of the actual Möbius weights. -/
theorem fullSum_approximation {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q)
    (V : ℕ) (b : ℕ → ℝ) (hb : ∀ d ∈ Icc 1 V, |b d| ≤ 1)
    {H θ η : ℝ} (hH : 0 < H) (hphase : PhaseIdentity θ q a η)
    (hqH : (q : ℝ) ≤ H) (hη : |η| ≤ 2/((q : ℝ)*H)) :
    ‖fullSum V b H θ - completeAverage q a V b * oscillatoryIntegral H η‖ ≤
      poissonConstant * Real.sqrt H * (V : ℝ)^2 := by
  have he : fullSum V b H θ - completeAverage q a V b * oscillatoryIntegral H η =
      ∑ v ∈ Icc 1 V, ((v : ℝ)*mobiusWeight V b v : ℂ) *
        ((∑' n : ℤ, kernel H θ ((v : ℝ)*n)) -
          gaussMean q a v*((v : ℂ)⁻¹*oscillatoryIntegral H η)) := by
    unfold fullSum completeAverage
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro v hv
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (mem_Icc.mp hv).1 : v ≠ 0)
    push_cast
    field_simp
    ring
  rw [he]
  calc
    _ ≤ ∑ v ∈ Icc 1 V, ‖((v : ℝ)*mobiusWeight V b v : ℂ) *
        ((∑' n : ℤ, kernel H θ ((v : ℝ)*n)) -
          gaussMean q a v*((v : ℂ)⁻¹*oscillatoryIntegral H η))‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ Icc 1 V, ((v : ℝ)*|mobiusWeight V b v|) *
        (poissonConstant*Real.sqrt H) := by
      apply sum_le_sum
      intro v hv
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg v : (0 : ℝ) ≤ v)]
      apply mul_le_mul_of_nonneg_left
        (dilated_gaussian_approximation ha (mem_Icc.mp hv).1 hH hphase hqH hη)
        (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    _ = (∑ v ∈ Icc 1 V, (v : ℝ)*|mobiusWeight V b v|)*(poissonConstant*Real.sqrt H) := by rw [sum_mul]
    _ ≤ (V : ℝ)^2*(poissonConstant*Real.sqrt H) :=
      mul_le_mul_of_nonneg_right (sum_mul_abs_mobiusWeight_le V b hb) (by unfold poissonConstant; positivity)
    _ = _ := by ring

theorem fullSum_cutSum_error (V : ℕ) (b : ℕ → ℝ)
    (hb : ∀ d ∈ Icc 1 V, |b d| ≤ 1) {H : ℝ} (hH : 0 < H) (θ N : ℝ) :
    ‖fullSum V b H θ - cutSum V b H θ N‖ ≤ cutoffError H N*(V : ℝ)^2 := by
  unfold fullSum cutSum
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ Icc 1 V, ‖((v : ℝ)*mobiusWeight V b v : ℂ) *
      (∑' n : ℤ, kernel H θ ((v : ℝ)*n)) -
      ((v : ℝ)*mobiusWeight V b v : ℂ)*(∑' n : ℤ, cutoffKernel H θ v N n)‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ Icc 1 V, ((v : ℝ)*|mobiusWeight V b v|)*cutoffError H N := by
      apply sum_le_sum
      intro v hv
      rw [← mul_sub]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg v : (0 : ℝ) ≤ v)]
      exact mul_le_mul_of_nonneg_left (cutoff_error_uniform hH θ N (mem_Icc.mp hv).1)
        (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    _ = (∑ v ∈ Icc 1 V, (v : ℝ)*|mobiusWeight V b v|)*cutoffError H N := by rw [sum_mul]
    _ ≤ (V : ℝ)^2*cutoffError H N :=
      mul_le_mul_of_nonneg_right (sum_mul_abs_mobiusWeight_le V b hb) (cutoffError_nonneg hH.le N)
    _ = _ := by ring

theorem cutSum_approximation {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q)
    (V : ℕ) (b : ℕ → ℝ) (hb : ∀ d ∈ Icc 1 V, |b d| ≤ 1)
    {H θ η : ℝ} (hH : 0 < H) (hphase : PhaseIdentity θ q a η)
    (hqH : (q : ℝ) ≤ H) (hη : |η| ≤ 2/((q : ℝ)*H)) (N : ℝ) :
    ‖cutSum V b H θ N - completeAverage q a V b * oscillatoryIntegral H η‖ ≤
      analyticError V H N := by
  calc
    _ ≤ ‖cutSum V b H θ N - fullSum V b H θ‖ +
      ‖fullSum V b H θ - completeAverage q a V b * oscillatoryIntegral H η‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ cutoffError H N*(V : ℝ)^2 + poissonConstant*Real.sqrt H*(V : ℝ)^2 := by
      rw [norm_sub_rev (cutSum V b H θ N)]
      exact add_le_add (fullSum_cutSum_error V b hb hH θ N)
        (fullSum_approximation ha V b hb hH hphase hqH hη)
    _ = _ := by unfold analyticError; ring

/-- Changing from the dilation index to the surviving square frequency. -/
lemma sum_dilation {E : Type*} [AddCommMonoid E] (F : ℕ → E) (X v : ℕ) (hv : 0 < v) :
    (∑ n ∈ Icc 1 X, if v*n ≤ X then F (v*n) else 0) =
      ∑ m ∈ Icc 1 X, if v ∣ m then F m else 0 := by
  classical
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun n _ => v*n)
  · intro n hn
    obtain ⟨hn, hbound⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith [mem_Icc.mp hn], hbound⟩, dvd_mul_right v n⟩
  · intro n hn n' hn' he
    exact Nat.eq_of_mul_eq_mul_left hv he
  · intro m hm
    obtain ⟨hm, hdiv⟩ := mem_filter.mp hm
    refine ⟨m/v, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, Nat.mul_div_cancel' hdiv⟩
    · have hmpos : 0 < m := (mem_Icc.mp hm).1
      exact Nat.div_pos (Nat.le_of_dvd hmpos hdiv) hv
    · exact (Nat.div_le_self _ _).trans (mem_Icc.mp hm).2
    · simpa [Nat.mul_div_cancel' hdiv] using (mem_Icc.mp hm).2
  · intro n hn
    rfl

/-- Explicit square-frequency coefficients; the signed Möbius weights are
collected over the divisors of the frequency root. -/
def squareCoefficients (V : ℕ) (b : ℕ → ℝ) (H : ℝ) (m : ℕ) : ℝ :=
  2 * Real.exp (-(m : ℝ)^2/H^2) *
    ∑ v ∈ Icc 1 V, if v ∣ m then (v : ℝ)*mobiusWeight V b v else 0

/-- The constructed cutoff is exactly a real square-frequency polynomial. -/
theorem cutSum_re_eq_polynomial (V N : ℕ) (b : ℕ → ℝ) {H : ℝ} (hH : 0 < H) (θ : ℝ) :
    (cutSum V b H θ N).re = squarePolynomial (Nat.sqrt N) 0 (squareCoefficients V b H) θ := by
  classical
  have hd (v : ℕ) (hv : v ∈ Icc 1 V) :
      (∑' n : ℤ, cutoffKernel H θ v N n).re =
        2 * ∑ m ∈ Icc 1 (Nat.sqrt N), if v ∣ m then
          Real.exp (-(m : ℝ)^2/H^2)*Real.cos (2*Real.pi*(m : ℝ)^2*θ) else 0 := by
    rw [cutoffKernel_tsum_finite_nat hH (mem_Icc.mp hv).1,
      sum_dilation (fun m : ℕ => kernel H θ (m : ℝ)) _ _ (mem_Icc.mp hv).1]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.re_sum]
    congr 1
    apply sum_congr rfl
    intro m hm
    split_ifs <;> simp [kernel_re, mul_comm, mul_left_comm, mul_assoc]
  have hre : (cutSum V b H θ N).re = ∑ v ∈ Icc 1 V,
      ((v : ℝ)*mobiusWeight V b v) * (2 * ∑ m ∈ Icc 1 (Nat.sqrt N), if v ∣ m then
        Real.exp (-(m : ℝ)^2/H^2)*Real.cos (2*Real.pi*(m : ℝ)^2*θ) else 0) := by
    unfold cutSum
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro v hv
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero]
    rw [hd v hv]
  rw [hre]
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  unfold squarePolynomial squareCoefficients
  simp only [zero_add]
  apply sum_congr rfl
  intro m hm
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro v hv
  split_ifs <;> ring

lemma completeAverage_one (V : ℕ) (b : ℕ → ℝ) (hV : 1 ≤ V) (hb : b 1 = 1) :
    completeAverage 1 0 V b = 1 := by
  have hsum := sum_mobiusWeight V b hV hb
  simpa [completeAverage, gaussMean, quadraticSum_zero, ← Complex.ofReal_sum] using
    congrArg (fun x : ℝ => (x : ℂ)) hsum

lemma phaseIdentity_zero : PhaseIdentity 0 1 0 0 := by
  intro n
  simp

lemma cutSum_zero_lower (V N : ℕ) (b : ℕ → ℝ) (hV : 1 ≤ V) (hb1 : b 1 = 1)
    (hb : ∀ d ∈ Icc 1 V, |b d| ≤ 1) {H : ℝ} (hH : 1 ≤ H) :
    Real.sqrt Real.pi * H - analyticError V H N ≤ (cutSum V b H 0 N).re := by
  have hh := cutSum_approximation (q := 1) (a := 0) (by decide) V b hb
    (zero_lt_one.trans_le hH) phaseIdentity_zero (by simpa using hH) (by simp only [abs_zero, Nat.cast_one, one_mul]; positivity) N
  rw [completeAverage_one V b hV hb1, one_mul, integral_zero (zero_lt_one.trans_le hH)] at hh
  have hr := (Complex.abs_re_le_norm (cutSum V b H 0 N - (Real.sqrt Real.pi*H : ℝ))).trans hh
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  linarith [(abs_le.mp hr).1]

lemma cutSum_completed_approximation {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q)
    (V : ℕ) (b : ℕ → ℝ) (hb : ∀ d ∈ Icc 1 V, |b d| ≤ 1)
    {H θ η δ : ℝ} (hH : 0 < H) (hphase : PhaseIdentity θ q a η)
    (hqH : (q : ℝ) ≤ H) (hη : |η| ≤ 2/((q : ℝ)*H)) (N : ℝ)
    (hδ : 0 ≤ δ) (hcompletion : ‖completeAverage q a V b - completedAverage q a b‖ ≤ δ) :
    ‖cutSum V b H θ N - completedAverage q a b * oscillatoryIntegral H η‖ ≤
      analyticError V H N + Real.sqrt Real.pi*H*δ := by
  calc
    _ ≤ ‖cutSum V b H θ N - completeAverage q a V b*oscillatoryIntegral H η‖ +
      ‖completeAverage q a V b*oscillatoryIntegral H η -
        completedAverage q a b*oscillatoryIntegral H η‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ analyticError V H N + δ*(Real.sqrt Real.pi*H) := by
      apply add_le_add (cutSum_approximation ha V b hb hH hphase hqH hη N)
      rw [← sub_mul, norm_mul]
      exact mul_le_mul hcompletion (integral_norm_le hH η) (norm_nonneg _) hδ
    _ = _ := by ring

/-- A finite witness obtained from the actual Gaussian combination. Its only
number-theoretic inputs are sector and completion estimates for finite Gauss
averages, which are discharged for the explicit averaged weights below. -/
theorem finite_witness (V N : ℕ) (b : ℕ → ℝ) (hV : 1 ≤ V) (hb1 : b 1 = 1)
    (hb : ∀ d ∈ Icc 1 V, |b d| ≤ 1) {H δ : ℝ} (hH : 2 ≤ H) (hδ : 0 ≤ δ)
    (hmajor : ∀ (q a : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩;
      (q : ℝ) ≤ H → a.Coprime q →
        InQuarterSector (completedAverage q a b) ∧
        ‖completeAverage q a V b - completedAverage q a b‖ ≤ δ)
    (hsmall : analyticError V H N ≤ Real.sqrt Real.pi*H/2) :
    ∃ a₀ : ℝ, ∃ a : ℕ → ℝ, IsSquareWitness (Nat.sqrt N) a₀ a ∧ 0 ≤ a₀ ∧
      a₀ ≤ (2/Real.sqrt Real.pi)*(analyticError V H N/H) + 2*δ := by
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hE : 0 ≤ analyticError V H N := by
    unfold analyticError poissonConstant
    exact mul_nonneg (add_nonneg (by positivity) (cutoffError_nonneg hH0.le N)) (sq_nonneg _)
  let ε := analyticError V H N + Real.sqrt Real.pi*H*δ
  have hε : 0 ≤ ε := add_nonneg hE (by positivity)
  have hlower : ∀ θ : ℝ, -ε ≤ squarePolynomial (Nat.sqrt N) 0 (squareCoefficients V b H) θ := by
    intro θ
    obtain ⟨q, a, η, hq, hqH, ha, hη, hphase⟩ := Dirichlet.exists_quadratic_approximation θ hH
    letI : NeZero q := ⟨hq.ne'⟩
    obtain ⟨hsector, herr⟩ := hmajor q a hq hqH ha
    rw [← cutSum_re_eq_polynomial V N b hH0 θ]
    exact real_lower_bound_of_approx hsector (integral_quarter_sector hH0 η).le
      (cutSum_completed_approximation ha V b hb hH0 hphase hqH hη N hδ herr)
  have hmass : Real.sqrt Real.pi*H/2 ≤ squarePolynomial (Nat.sqrt N) 0 (squareCoefficients V b H) 0 := by
    rw [← cutSum_re_eq_polynomial V N b hH0 0]
    linarith [cutSum_zero_lower V N b hV hb1 hb hH1]
  have hm : 0 < Real.sqrt Real.pi*H/2 := by positivity
  let B := squarePolynomial (Nat.sqrt N) 0 (squareCoefficients V b H) 0
  refine ⟨ε/(ε+B), (fun n => squareCoefficients V b H n/(ε+B)),
    normalize_witness _ _ ε hε (hm.trans_le hmass) hlower, ?_⟩
  have hconst := normalized_constant_bound ε B (Real.sqrt Real.pi*H/2) hε hm hmass
  refine ⟨hconst.1, hconst.2.trans ?_⟩
  have he : ε/(Real.sqrt Real.pi*H/2) =
      (2/Real.sqrt Real.pi)*(analyticError V H N/H) + 2*δ := by
    dsimp [ε]
    field_simp
    ring
  exact he.le

end Squares.UpperConstruction
