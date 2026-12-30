import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic
import Squares.GaussBounds

/-!
# The Gaussian integral in the square-witness construction

These are unconditional analytic identities for the actual Gaussian kernel in
the manuscript. Complex half powers use the principal logarithm, hence the
principal square root. The positivity hypothesis is only the scale `H > 0`.
-/

open MeasureTheory Set Filter Asymptotics
open scoped BigOperators FourierTransform

namespace Squares.Gaussian

noncomputable section

/-- The complex quadratic coefficient after combining damping and oscillation. -/
def coefficient (H η : ℝ) : ℂ := (H : ℂ)⁻¹ ^ 2 - 2 * Real.pi * Complex.I * η

/-- The Gaussian with the paper's `e(t) = exp(2πit)` convention. -/
def kernel (H η x : ℝ) : ℂ :=
  (Real.exp (-x ^ 2 / H ^ 2) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * η * (x : ℂ) ^ 2)

/-- The actual Lebesgue integral `I_H(η)`. -/
def oscillatoryIntegral (H η : ℝ) : ℂ := ∫ x : ℝ, kernel H η x

lemma coefficient_re (H η : ℝ) : (coefficient H η).re = H⁻¹ ^ 2 := by
  simp [coefficient, ← Complex.ofReal_inv, ← Complex.ofReal_pow]

lemma coefficient_re_pos {H : ℝ} (hH : 0 < H) (η : ℝ) :
    0 < (coefficient H η).re := by
  rw [coefficient_re]
  positivity

lemma coefficient_ne_zero {H : ℝ} (hH : 0 < H) (η : ℝ) : coefficient H η ≠ 0 := by
  intro h
  have hh := coefficient_re_pos hH η
  simp [h] at hh

lemma kernel_eq (H η x : ℝ) :
    kernel H η x = Complex.exp (-coefficient H η * (x : ℂ) ^ 2) := by
  unfold kernel coefficient
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma integrable_kernel {H : ℝ} (hH : 0 < H) (η : ℝ) : Integrable (kernel H η) := by
  change Integrable (fun x : ℝ => kernel H η x)
  simp_rw [kernel_eq]
  exact integrable_cexp_neg_mul_sq (coefficient_re_pos hH η)

/-- Evaluation of the manuscript's oscillatory integral. This is equivalent to
`sqrt(π) H / sqrt(1 - 2πiηH²)` with the principal square root. -/
theorem integral_formula {H : ℝ} (hH : 0 < H) (η : ℝ) :
    oscillatoryIntegral H η =
      (Real.pi / coefficient H η : ℂ) ^ (1 / 2 : ℂ) := by
  unfold oscillatoryIntegral
  simp_rw [kernel_eq]
  exact integral_gaussian_complex (coefficient_re_pos hH η)

lemma ratio_re_pos {H : ℝ} (hH : 0 < H) (η : ℝ) :
    0 < (Real.pi / coefficient H η : ℂ).re := by
  rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
  exact mul_pos Real.pi_pos (div_pos (coefficient_re_pos hH η)
    (Complex.normSq_pos.mpr (coefficient_ne_zero hH η)))

/-- The principal square root halves the argument on the right half-plane. -/
lemma half_power_arg {z : ℂ} (hz : 0 < z.re) :
    Complex.arg (z ^ (1 / 2 : ℂ)) = Complex.arg z / 2 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hb := abs_lt.mp harg
  rw [Complex.cpow_def_of_ne_zero hz0, ← Complex.log_im,
    Complex.log_exp]
  · simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]
  · simp only [Complex.mul_im, Complex.log_im]
    norm_num
    linarith [Real.pi_pos]
  · simp only [Complex.mul_im, Complex.log_im]
    norm_num
    linarith [Real.pi_pos]

/-- The strict sector assertion used in the last section of the manuscript. -/
theorem integral_arg_bound {H : ℝ} (hH : 0 < H) (η : ℝ) :
    |Complex.arg (oscillatoryIntegral H η)| < Real.pi / 4 := by
  rw [integral_formula hH, half_power_arg (ratio_re_pos hH η), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (ratio_re_pos hH η))
  linarith

/-- The Gaussian integral is nonzero. -/
lemma integral_ne_zero {H : ℝ} (hH : 0 < H) (η : ℝ) :
    oscillatoryIntegral H η ≠ 0 := by
  rw [integral_formula hH]
  apply Complex.cpow_ne_zero_iff.mpr
  left
  exact div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (coefficient_ne_zero hH η)

/-- Fourier-transform formula, before elementary simplification of its norm. -/
theorem kernel_fourier {H : ℝ} (hH : 0 < H) (η ξ : ℝ) :
    (𝓕 (kernel H η)) ξ =
      (Real.pi / coefficient H η : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-((2 * Real.pi * ξ : ℝ) : ℂ) ^ 2 / (4 * coefficient H η)) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  simp_rw [kernel_eq, smul_eq_mul]
  have h := fourierIntegral_gaussian (coefficient_re_pos hH η)
    (-2 * Real.pi * ξ : ℂ)
  convert h using 1
  · congr 1
    ext x
    congr 2
    push_cast
    ring
  · congr 2
    push_cast
    ring


lemma half_power_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = z := by
  rw [← Complex.cpow_mul_nat]
  norm_num

lemma integral_sq {H : ℝ} (hH : 0 < H) (η : ℝ) :
    oscillatoryIntegral H η ^ (2 : ℕ) = Real.pi / coefficient H η := by
  rw [integral_formula hH, half_power_sq]

/-- The coordinate form of the strict quarter-sector bound, avoiding arguments
in subsequent algebraic positivity arguments. -/
theorem integral_quarter_sector {H : ℝ} (hH : 0 < H) (η : ℝ) :
    |(oscillatoryIntegral H η).im| < (oscillatoryIntegral H η).re := by
  have harg := integral_arg_bound hH η
  have hsmall : |Complex.arg (oscillatoryIntegral H η)| < Real.pi / 2 := by
    linarith [Real.pi_pos]
  have hp := (Complex.abs_arg_lt_pi_div_two_iff.mp hsmall).resolve_right
    (integral_ne_zero hH η)
  have hs : 0 < (oscillatoryIntegral H η ^ (2 : ℕ)).re := by
    rw [integral_sq hH]
    exact ratio_re_pos hH η
  simp only [pow_two, Complex.mul_re] at hs
  apply abs_lt.mpr
  constructor <;> nlinarith

lemma kernel_norm (H η x : ℝ) :
    ‖kernel H η x‖ = Real.exp (-x ^ 2 / H ^ 2) := by
  rw [kernel_eq, Complex.norm_exp]
  congr 1
  simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re, coefficient_re]
  ring

lemma real_gaussian_integral {H : ℝ} (hH : 0 < H) :
    (∫ x : ℝ, Real.exp (-x ^ 2 / H ^ 2)) = Real.sqrt Real.pi * H := by
  have hh := integral_gaussian (H⁻¹ ^ 2)
  have hf : (fun x : ℝ => Real.exp (-x ^ 2 / H ^ 2)) =
      (fun x : ℝ => Real.exp (-(H⁻¹ ^ 2) * x ^ 2)) := by
    ext x
    congr 1
    ring
  rw [hf, hh]
  have heq : Real.pi / (H⁻¹ ^ 2) = Real.pi * H ^ 2 := by
    field_simp
  rw [heq, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq_eq_abs, abs_of_pos hH]

/-- The uniform size bound on the Gaussian integral used with arithmetic errors. -/
theorem integral_norm_le {H : ℝ} (hH : 0 < H) (η : ℝ) :
    ‖oscillatoryIntegral H η‖ ≤ Real.sqrt Real.pi * H := by
  calc
    ‖oscillatoryIntegral H η‖ ≤ ∫ x : ℝ, ‖kernel H η x‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, Real.exp (-x ^ 2 / H ^ 2) := by simp_rw [kernel_norm]
    _ = Real.sqrt Real.pi * H := real_gaussian_integral hH

/-- At frequency zero the integral has its full real Gaussian mass. -/
theorem integral_zero {H : ℝ} (hH : 0 < H) :
    oscillatoryIntegral H 0 = (Real.sqrt Real.pi * H : ℝ) := by
  have hk : kernel H 0 = fun x : ℝ => (Real.exp (-x ^ 2 / H ^ 2) : ℂ) := by
    funext x
    simp [kernel]
  rw [oscillatoryIntegral, hk]
  change (∫ x : ℝ, (Real.exp (-x ^ 2 / H ^ 2) : ℂ)) = _
  exact (integral_complex_ofReal (f := fun x : ℝ => Real.exp (-x ^ 2 / H ^ 2))).trans
    (congrArg Complex.ofReal (real_gaussian_integral hH))


/-- Fourier transform of a general complex Gaussian on the right half-plane. -/
lemma gaussian_fourier {a : ℂ} (ha : 0 < a.re) :
    (𝓕 (fun x : ℝ => Complex.exp (-a * (x : ℂ) ^ 2))) =
      fun ξ : ℝ => (Real.pi / a : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-Real.pi ^ 2 * (ξ : ℂ) ^ 2 / a) := by
  funext ξ
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have h := fourierIntegral_gaussian ha (-2 * Real.pi * ξ : ℂ)
  convert h using 1
  · congr 1
    ext x
    congr 2
    push_cast
    ring
  · congr 2
    ring

/-- Poisson summation for a translated complex Gaussian, proved from the
actual decay estimates, with no summability or Fourier identity hypotheses. -/
theorem gaussian_poisson {a : ℂ} (ha : 0 < a.re) (x : ℝ) :
    (∑' n : ℤ, Complex.exp (-a * ((x : ℂ) + n) ^ 2)) =
      ∑' n : ℤ, ((Real.pi / a : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-Real.pi ^ 2 * (n : ℂ) ^ 2 / a)) *
          Complex.exp (2 * Real.pi * Complex.I * n * x) := by
  let f : ℝ → ℂ := fun y => Complex.exp (-a * (y : ℂ) ^ 2)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hf : f =O[cocompact ℝ] (fun y : ℝ => |y| ^ (-2 : ℝ)) :=
    (isLittleO_exp_neg_mul_sq_cocompact ha (-2)).isBigO
  have ha0 : a ≠ 0 := by intro hz; simp [hz] at ha
  have hratio : 0 < (Real.pi ^ 2 / a : ℂ).re := by
    rw [div_eq_mul_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_pos (sq_pos_of_pos Real.pi_pos)
      (div_pos ha (Complex.normSq_pos.mpr ha0))
  have hF : (𝓕 f) =O[cocompact ℝ] (fun y : ℝ => |y| ^ (-2 : ℝ)) := by
    rw [show f = (fun y : ℝ => Complex.exp (-a * (y : ℂ) ^ 2)) from rfl,
      gaussian_fourier ha]
    have hh := (isLittleO_exp_neg_mul_sq_cocompact hratio (-2)).isBigO.const_mul_left
      ((Real.pi / a : ℂ) ^ (1 / 2 : ℂ))
    convert hh using 1
    ext y
    congr 2
    ring
  have hp := Real.tsum_eq_tsum_fourierIntegral_of_rpow_decay hc (by norm_num : (1 : ℝ) < 2)
    hf hF x
  simpa only [f, gaussian_fourier ha, fourier_coe_apply, Complex.ofReal_add,
    Complex.ofReal_intCast, Complex.ofReal_one, div_one] using hp

/-- Poisson summation after passing to the residue progression `q n + r`.
The parameter `a` here is the full coefficient of `x²`; in the manuscript
it is `(v/H)² - 2πiηv²`. -/
theorem gaussian_residue_poisson {a : ℂ} (ha : 0 < a.re) {q : ℝ} (hq : 0 < q)
    (r : ℝ) :
    (∑' n : ℤ, Complex.exp (-a * ((q : ℂ) * n + r) ^ 2)) =
      ∑' n : ℤ, ((Real.pi / (a * (q : ℂ) ^ 2) : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-Real.pi ^ 2 * (n : ℂ) ^ 2 / (a * (q : ℂ) ^ 2))) *
          Complex.exp (2 * Real.pi * Complex.I * n * r / q) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have haq : 0 < (a * (q : ℂ) ^ 2).re := by
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos ha (sq_pos_of_pos hq)
  have hh := gaussian_poisson haq (r / q)
  convert hh using 1
  · congr 1
    ext n
    congr 1
    push_cast
    field_simp
    ring
  · congr 1
    ext n
    congr 2
    push_cast
    ring


/-- Exact norm of the Fourier transform of a complex Gaussian. -/
theorem gaussian_fourier_norm {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
    ‖(𝓕 (fun x : ℝ => Complex.exp (-a * (x : ℂ) ^ 2))) ξ‖ =
      Real.sqrt (Real.pi / ‖a‖) *
        Real.exp (-Real.pi ^ 2 * ξ ^ 2 * a.re / Complex.normSq a) := by
  rw [gaussian_fourier ha, norm_mul, Complex.norm_exp]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf, Complex.norm_cpow_real, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Real.sqrt_eq_rpow]
  congr 2
  have heq : (-Real.pi ^ 2 * (ξ : ℂ) ^ 2 : ℂ) =
      ((-Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]

lemma finite_positive_gaussian_sum_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∑ i ∈ Finset.range n, Real.exp (-a * ((i + 1 : ℕ) : ℝ) ^ 2)) ≤
      Real.sqrt (Real.pi / a) / 2 := by
  have hm : AntitoneOn (fun x : ℝ => Real.exp (-a * x ^ 2))
      (Icc (0 : ℝ) (0 + n)) := by
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    have hs : x ^ 2 ≤ y ^ 2 := (sq_le_sq₀ hx.1 hy.1).mpr hxy
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hs)]
  have hh := hm.sum_le_integral
  simp only [zero_add] at hh
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n)] at hh
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) n, Real.exp (-a * x ^ 2) := hh
    _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) := by
      apply setIntegral_mono_set (integrable_exp_neg_mul_sq ha).integrableOn
      · exact Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)
      · exact Filter.Eventually.of_forall (fun x hx => hx.1)
    _ = Real.sqrt (Real.pi / a) / 2 := integral_gaussian_Ioi a

lemma positive_gaussian_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
  summable_of_sum_range_le (fun _ => (Real.exp_pos _).le)
    (finite_positive_gaussian_sum_le ha)

lemma positive_gaussian_sum_le {a : ℝ} (ha : 0 < a) :
    (∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
      Real.sqrt (Real.pi / a) / 2 :=
  Real.tsum_le_of_sum_range_le (fun _ => (Real.exp_pos _).le)
    (finite_positive_gaussian_sum_le ha)

/-- The precise Gaussian-tail estimate used for all nonzero Fourier modes. -/
theorem nonzero_gaussian_sum_le {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, if n = 0 then 0 else Real.exp (-a * (n : ℝ) ^ 2)) ≤
      Real.sqrt (Real.pi / a) := by
  let f : ℤ → ℝ := fun n => if n = 0 then 0 else Real.exp (-a * (n : ℝ) ^ 2)
  have hp : (fun n : ℕ => f (n + 1)) =
      (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    funext n
    have hn0 : (n : ℤ) + 1 ≠ 0 := by omega
    simp only [f, if_neg hn0, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Nat.cast_add, Nat.cast_one]
  have hn : (fun n : ℕ => f (-(n + 1))) =
      (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    funext n
    have hn0 : -((n : ℤ) + 1) ≠ 0 := by omega
    simp only [f, if_neg hn0, Int.cast_neg, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Nat.cast_add, Nat.cast_one, neg_sq]
  have hps : Summable (fun n : ℕ => f (n + 1)) := by rw [hp]; exact positive_gaussian_summable ha
  have hns : Summable (fun n : ℕ => f (-(n + 1))) := by rw [hn]; exact positive_gaussian_summable ha
  change (∑' n : ℤ, f n) ≤ _
  rw [tsum_of_add_one_of_neg_add_one hps hns, hp, hn]
  have hb := positive_gaussian_sum_le ha
  simp only [f, if_pos rfl]
  linarith


lemma positive_real_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((r : ℂ) * z) ^ w = (r : ℂ) ^ w * z ^ w := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz),
    Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hz,
    Complex.log_ofReal_mul hr hz, Complex.ofReal_log hr.le, add_mul, Complex.exp_add]

lemma positive_real_half_power {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf, ← Complex.ofReal_cpow hr, ← Real.sqrt_eq_rpow]

/-- The factor introduced by scaling a Gaussian variable. -/
lemma gaussian_amplitude_scale {a : ℂ} (ha : 0 < a.re) {q : ℝ} (hq : 0 < q) :
    (Real.pi / (a * (q : ℂ) ^ 2) : ℂ) ^ (1 / 2 : ℂ) =
      (q : ℂ)⁻¹ * (Real.pi / a : ℂ) ^ (1 / 2 : ℂ) := by
  have ha0 : a ≠ 0 := by intro hz; simp [hz] at ha
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have heq : (Real.pi / (a * (q : ℂ) ^ 2) : ℂ) =
      ((q⁻¹ ^ 2 : ℝ) : ℂ) * (Real.pi / a) := by
    push_cast
    field_simp
    left
    ring
  rw [heq, positive_real_mul_cpow (sq_pos_of_pos (inv_pos.mpr hq))
    (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ha0),
    positive_real_half_power (sq_nonneg _), Real.sqrt_sq_eq_abs,
    abs_of_pos (inv_pos.mpr hq), Complex.ofReal_inv]

/-- The denominator appearing in the manuscript's displayed integral formula. -/
def denominator (H η : ℝ) : ℂ := 1 - 2 * Real.pi * Complex.I * η * (H : ℂ) ^ 2

lemma denominator_re (H η : ℝ) : (denominator H η).re = 1 := by
  simp [denominator, ← Complex.ofReal_pow]

lemma denominator_ne_zero (H η : ℝ) : denominator H η ≠ 0 := by
  intro hz
  have hh := denominator_re H η
  simp [hz] at hh

/-- The manuscript's exact principal-square-root formula. -/
theorem integral_formula_root {H : ℝ} (hH : 0 < H) (η : ℝ) :
    oscillatoryIntegral H η =
      (Real.sqrt Real.pi * H : ℝ) / (denominator H η) ^ (1 / 2 : ℂ) := by
  have hH0 : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  have hz := denominator_ne_zero H η
  have hc : coefficient H η = denominator H η * ((H⁻¹ : ℝ) : ℂ) ^ 2 := by
    unfold coefficient denominator
    push_cast
    field_simp
    ring
  rw [integral_formula hH, hc, gaussian_amplitude_scale
    (by rw [denominator_re]; norm_num) (inv_pos.mpr hH),
    Complex.ofReal_inv, inv_inv]
  have harg : Complex.arg (denominator H η) ≠ Real.pi := by
    have hh := Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl (show 0 < (denominator H η).re by rw [denominator_re]; norm_num))
    intro heq
    rw [heq, abs_of_pos Real.pi_pos] at hh
    linarith [Real.pi_pos]
  rw [div_eq_mul_inv, positive_real_mul_cpow Real.pi_pos (inv_ne_zero hz),
    positive_real_half_power Real.pi_pos.le, Complex.inv_cpow _ _ harg]
  push_cast
  ring


lemma nonzero_gaussian_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => if n = 0 then 0 else Real.exp (-a * (n : ℝ) ^ 2)) := by
  let f : ℤ → ℝ := fun n => if n = 0 then 0 else Real.exp (-a * (n : ℝ) ^ 2)
  have hp : (fun n : ℕ => f (n + 1)) =
      (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    funext n
    have hn0 : (n : ℤ) + 1 ≠ 0 := by omega
    simp only [f, if_neg hn0, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Nat.cast_add, Nat.cast_one]
  have hn : (fun n : ℕ => f (-(n + 1))) =
      (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    funext n
    have hn0 : -((n : ℤ) + 1) ≠ 0 := by omega
    simp only [f, if_neg hn0, Int.cast_neg, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Nat.cast_add, Nat.cast_one, neg_sq]
  have hps : Summable (fun n : ℕ => f (n + 1)) := by rw [hp]; exact positive_gaussian_summable ha
  have hns : Summable (fun n : ℕ => f (-(n + 1))) := by rw [hn]; exact positive_gaussian_summable ha
  exact Summable.of_add_one_of_neg_add_one hps hns

/-- Decay coefficient after sampling a Fourier-transformed Gaussian at `ℓ/q`. -/
def fourierDecay (b : ℂ) (q : ℝ) : ℝ :=
  Real.pi ^ 2 * b.re / (Complex.normSq b * q ^ 2)

lemma fourierDecay_pos {b : ℂ} (hb : 0 < b.re) {q : ℝ} (hq : 0 < q) :
    0 < fourierDecay b q := by
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  exact div_pos (mul_pos (sq_pos_of_pos Real.pi_pos) hb)
    (mul_pos (Complex.normSq_pos.mpr hb0) (sq_pos_of_pos hq))

/-- A fully quantitative bound for the nonzero-frequency Poisson terms.
The general multiplier hypothesis is specialized to actual Gauss sums below. -/
theorem gaussian_fourier_tail_bound {b : ℂ} (hb : 0 < b.re) {q : ℝ} (hq : 0 < q)
    (C : ℤ → ℂ) {K : ℝ} (hK : 0 ≤ K) (hC : ∀ n, ‖C n‖ ≤ K) :
    ‖∑' n : ℤ, if n = 0 then 0 else
      C n * (𝓕 (fun x : ℝ => Complex.exp (-b * (x : ℂ) ^ 2))) ((n : ℝ) / q)‖ ≤
      K * Real.sqrt (Real.pi / ‖b‖) * Real.sqrt (Real.pi / fourierDecay b q) := by
  let g : ℤ → ℂ := fun n => if n = 0 then 0 else
    C n * (𝓕 (fun x : ℝ => Complex.exp (-b * (x : ℂ) ^ 2))) ((n : ℝ) / q)
  let major : ℤ → ℝ := fun n =>
    (K * Real.sqrt (Real.pi / ‖b‖)) *
      (if n = 0 then 0 else Real.exp (-fourierDecay b q * (n : ℝ) ^ 2))
  have hm : Summable major :=
    (nonzero_gaussian_summable (fourierDecay_pos hb hq)).mul_left _
  have hpoint : ∀ n, ‖g n‖ ≤ major n := by
    intro n
    by_cases hn : n = 0
    · simp [g, major, hn]
    · simp only [g, major, if_neg hn, norm_mul, gaussian_fourier_norm hb]
      have heq : -Real.pi ^ 2 * ((n : ℝ) / q) ^ 2 * b.re / Complex.normSq b =
          -fourierDecay b q * (n : ℝ) ^ 2 := by
        unfold fourierDecay
        ring
      rw [heq, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC n)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  have hnorm : Summable (fun n => ‖g n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hpoint hm
  change ‖∑' n, g n‖ ≤ _
  calc
    ‖∑' n, g n‖ ≤ ∑' n, ‖g n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, major n := hnorm.tsum_le_tsum hpoint hm
    _ = (K * Real.sqrt (Real.pi / ‖b‖)) *
        ∑' n : ℤ, if n = 0 then 0 else Real.exp (-fourierDecay b q * (n : ℝ) ^ 2) := by
      exact tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (nonzero_gaussian_sum_le (fourierDecay_pos hb hq))
      (mul_nonneg hK (Real.sqrt_nonneg _))

lemma poisson_bound_simplify {b : ℂ} (hb : 0 < b.re) {q : ℝ} (hq : 0 < q) :
    Real.sqrt (2 / q) * Real.sqrt (Real.pi / ‖b‖) *
      Real.sqrt (Real.pi / fourierDecay b q) =
        Real.sqrt (2 * q) * Real.sqrt (‖b‖ / b.re) := by
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  have hn : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  rw [← Real.sqrt_mul (div_nonneg (by norm_num) hq.le),
    ← Real.sqrt_mul (mul_nonneg (div_nonneg (by norm_num) hq.le)
      (div_nonneg Real.pi_pos.le hn.le)),
    ← Real.sqrt_mul (mul_nonneg (by norm_num) hq.le)]
  congr 1
  unfold fourierDecay
  rw [Complex.normSq_eq_norm_sq]
  field_simp
  ring

/-- The primitive quadratic Gauss-sum remainder bound in the Poisson argument.
All Fourier identities, summability, and Gauss-sum cancellation are proved. -/
theorem primitive_poisson_remainder_bound {q : ℕ} [NeZero q]
    (a : ZMod q) (ha : IsUnit a) {b : ℂ} (hb : 0 < b.re) :
    ‖∑' n : ℤ, if n = 0 then 0 else
      (Squares.GaussAlgebra.quadraticLinearSum a (n : ZMod q) / (q : ℂ)) *
        (𝓕 (fun x : ℝ => Complex.exp (-b * (x : ℂ) ^ 2))) ((n : ℝ) / q)‖ ≤
      Real.sqrt (2 * (q : ℝ)) * Real.sqrt (‖b‖ / b.re) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hh := gaussian_fourier_tail_bound hb hq
    (fun n : ℤ => Squares.GaussAlgebra.quadraticLinearSum a (n : ZMod q) / (q : ℂ))
    (Real.sqrt_nonneg (2 / (q : ℝ)))
    (fun n => Squares.GaussBounds.primitive_normalized_norm_le a (n : ZMod q) ha)
  rwa [poisson_bound_simplify hb hq] at hh


lemma coefficient_im (H η : ℝ) : (coefficient H η).im = -2 * Real.pi * η := by
  simp [coefficient, ← Complex.ofReal_inv, ← Complex.ofReal_pow]

lemma coefficient_norm_le (H η : ℝ) :
    ‖coefficient H η‖ ≤ H⁻¹ ^ 2 + 2 * Real.pi * |η| := by
  have hh := Complex.norm_le_abs_re_add_abs_im (coefficient H η)
  rw [coefficient_re, coefficient_im, abs_of_nonneg (sq_nonneg _)] at hh
  simpa [abs_mul, abs_of_pos Real.pi_pos] using hh

lemma coefficient_ratio_le {H : ℝ} (hH : 0 < H) (η : ℝ) :
    ‖coefficient H η‖ / (coefficient H η).re ≤ 1 + 2 * Real.pi * |η| * H ^ 2 := by
  apply (div_le_iff₀ (coefficient_re_pos hH η)).mpr
  calc
    ‖coefficient H η‖ ≤ H⁻¹ ^ 2 + 2 * Real.pi * |η| := coefficient_norm_le H η
    _ = (1 + 2 * Real.pi * |η| * H ^ 2) * (coefficient H η).re := by
      rw [coefficient_re]
      field_simp

/-- The bound that makes the Poisson error uniform over Dirichlet approximants. -/
lemma dirichlet_coefficient_bound {H q η : ℝ} (hH : 0 < H) (hq : 0 < q)
    (hqH : q ≤ H) (hη : |η| ≤ 2 / (q * H)) :
    q * (‖coefficient H η‖ / (coefficient H η).re) ≤ (1 + 4 * Real.pi) * H := by
  have hη' := (le_div_iff₀ (mul_pos hq hH)).mp hη
  calc
    q * (‖coefficient H η‖ / (coefficient H η).re) ≤
        q * (1 + 2 * Real.pi * |η| * H ^ 2) :=
      mul_le_mul_of_nonneg_left (coefficient_ratio_le hH η) hq.le
    _ = q + (2 * Real.pi * H) * (|η| * (q * H)) := by ring
    _ ≤ H + (2 * Real.pi * H) * 2 :=
      add_le_add hqH (mul_le_mul_of_nonneg_left hη' (by positivity))
    _ = (1 + 4 * Real.pi) * H := by ring

/-- The quadratic coefficient for the kernel with dilation `v`. -/
def scaledCoefficient (H η v : ℝ) : ℂ := (v : ℂ) ^ 2 * coefficient H η

lemma scaledCoefficient_re_pos {H v : ℝ} (hH : 0 < H) (hv : 0 < v) (η : ℝ) :
    0 < (scaledCoefficient H η v).re := by
  rw [scaledCoefficient, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_pos (sq_pos_of_pos hv) (coefficient_re_pos hH η)

lemma scaledCoefficient_ratio {H v : ℝ} (hv : 0 < v) (η : ℝ) :
    ‖scaledCoefficient H η v‖ / (scaledCoefficient H η v).re =
      ‖coefficient H η‖ / (coefficient H η).re := by
  rw [scaledCoefficient, ← Complex.ofReal_pow, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.re_ofReal_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hv.ne')

/-- The primitive Poisson error is `O(sqrt H)`, independently of the dilation.
The factor `v` present in the paper is supplied after this theorem. -/
theorem primitive_poisson_remainder_uniform {q : ℕ} [NeZero q]
    (a : ZMod q) (ha : IsUnit a) {H η v : ℝ} (hH : 0 < H) (hv : 0 < v)
    (hqH : (q : ℝ) ≤ H) (hη : |η| ≤ 2 / ((q : ℝ) * H)) :
    ‖∑' n : ℤ, if n = 0 then 0 else
      (Squares.GaussAlgebra.quadraticLinearSum a (n : ZMod q) / (q : ℂ)) *
        (𝓕 (fun x : ℝ => Complex.exp (-scaledCoefficient H η v * (x : ℂ) ^ 2)))
          ((n : ℝ) / q)‖ ≤
      Real.sqrt (2 * (1 + 4 * Real.pi)) * Real.sqrt H := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hh := primitive_poisson_remainder_bound a ha (scaledCoefficient_re_pos hH hv η)
  rw [scaledCoefficient_ratio hv η] at hh
  apply hh.trans
  rw [← Real.sqrt_mul (mul_nonneg (by norm_num) hq.le),
    ← Real.sqrt_mul (by positivity : 0 ≤ 2 * (1 + 4 * Real.pi))]
  apply Real.sqrt_le_sqrt
  have hdir := dirichlet_coefficient_bound hH hq hqH hη
  nlinarith


lemma full_gaussian_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hh := (nonzero_gaussian_summable ha).update 0 1
  convert hh using 1
  funext n
  by_cases hn : n = 0 <;> simp [Function.update, hn]

lemma full_gaussian_sum_le {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, Real.exp (-a * (n : ℝ) ^ 2)) ≤ 1 + Real.sqrt (Real.pi / a) := by
  rw [(full_gaussian_summable ha).tsum_eq_add_tsum_ite 0]
  simpa using add_le_add_left (nonzero_gaussian_sum_le ha) 1

lemma scaled_kernel_eq (H θ v x : ℝ) :
    kernel H θ (v * x) = Complex.exp (-scaledCoefficient H θ v * (x : ℂ) ^ 2) := by
  rw [kernel_eq]
  unfold scaledCoefficient
  congr 1
  push_cast
  ring

lemma scaled_kernel_integer_summable {H v : ℝ} (hH : 0 < H) (hv : 0 < v) (θ : ℝ) :
    Summable (fun n : ℤ => kernel H θ (v * n)) := by
  apply Summable.of_norm
  have hh := full_gaussian_summable (sq_pos_of_pos (div_pos hv hH))
  convert hh using 1
  funext n
  rw [kernel_norm]
  congr 1
  ring

/-- The cutoff appearing in the definition of the manuscript's finite sum. -/
def cutoffKernel (H θ v N : ℝ) (n : ℤ) : ℂ :=
  if n ≠ 0 ∧ v ^ 2 * (n : ℝ) ^ 2 ≤ N then kernel H θ (v * n) else 0

lemma cutoffKernel_summable {H v : ℝ} (hH : 0 < H) (hv : 0 < v) (θ N : ℝ) :
    Summable (cutoffKernel H θ v N) := by
  classical
  have hh := (scaled_kernel_integer_summable hH hv θ).indicator
    {n : ℤ | n ≠ 0 ∧ v ^ 2 * (n : ℝ) ^ 2 ≤ N}
  convert hh using 1
  funext n
  simp only [cutoffKernel, Set.indicator_apply, Set.mem_setOf_eq]

lemma gaussian_cutoff_pointwise {H : ℝ} (hH : 0 < H) (θ v N : ℝ) (n : ℤ) :
    ‖kernel H θ (v * n) - cutoffKernel H θ v N n‖ ≤
      (if n = 0 then 1 else 0) +
        Real.exp (-N / (2 * H ^ 2)) *
          Real.exp (-(v ^ 2 / (2 * H ^ 2)) * (n : ℝ) ^ 2) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp only [cutoffKernel, ne_eq, not_true_eq_false, false_and, if_false,
      Int.cast_zero, mul_zero, kernel, neg_zero, zero_div, Real.exp_zero,
      Complex.ofReal_one, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), Complex.exp_zero,
      one_mul, sub_zero, norm_one, if_true, mul_one]
    apply le_add_of_nonneg_right
    positivity
  · by_cases hcut : v ^ 2 * (n : ℝ) ^ 2 ≤ N
    · simp only [cutoffKernel, hn, ne_eq, not_false_eq_true, hcut, and_self,
        if_true, sub_self, norm_zero]
      positivity
    · simp only [cutoffKernel, hn, ne_eq, not_false_eq_true, hcut, and_false,
        if_false, sub_zero, zero_add, kernel_norm]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hH2 : 0 < 2 * H ^ 2 := by positivity
      have hh : N / (2 * H ^ 2) ≤ v ^ 2 * (n : ℝ) ^ 2 / (2 * H ^ 2) :=
        div_le_div_of_nonneg_right (le_of_lt (lt_of_not_ge hcut)) hH2.le
      ring_nf at hh ⊢
      linarith

/-- Quantitative restoration of zero and removal of the Gaussian cutoff. -/
theorem gaussian_cutoff_error {H v : ℝ} (hH : 0 < H) (hv : 0 < v) (θ N : ℝ) :
    ‖(∑' n : ℤ, kernel H θ (v * n)) - ∑' n : ℤ, cutoffKernel H θ v N n‖ ≤
      1 + Real.exp (-N / (2 * H ^ 2)) *
        (1 + Real.sqrt (Real.pi / (v ^ 2 / (2 * H ^ 2)))) := by
  classical
  let f : ℤ → ℂ := fun n => kernel H θ (v * n) - cutoffKernel H θ v N n
  let g : ℤ → ℝ := fun n => (if n = 0 then 1 else 0) +
    Real.exp (-N / (2 * H ^ 2)) * Real.exp (-(v ^ 2 / (2 * H ^ 2)) * (n : ℝ) ^ 2)
  have ha : 0 < v ^ 2 / (2 * H ^ 2) := by positivity
  have hg : Summable g := ((hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable).add
    ((full_gaussian_summable ha).mul_left _)
  have hpoint : ∀ n, ‖f n‖ ≤ g n := gaussian_cutoff_pointwise hH θ v N
  have hn : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint hg
  rw [← (scaled_kernel_integer_summable hH hv θ).tsum_sub (cutoffKernel_summable hH hv θ N)]
  change ‖∑' n, f n‖ ≤ _
  calc
    ‖∑' n, f n‖ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, g n := hn.tsum_le_tsum hpoint hg
    _ = 1 + Real.exp (-N / (2 * H ^ 2)) *
        ∑' n : ℤ, Real.exp (-(v ^ 2 / (2 * H ^ 2)) * (n : ℝ) ^ 2) := by
      rw [show g = (fun n : ℤ => (if n = 0 then 1 else 0) +
        Real.exp (-N / (2 * H ^ 2)) * Real.exp (-(v ^ 2 / (2 * H ^ 2)) * (n : ℝ) ^ 2)) from rfl,
        ((hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable).tsum_add ((full_gaussian_summable ha).mul_left _),
        tsum_ite_eq, tsum_mul_left]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (full_gaussian_sum_le ha)
      (Real.exp_pos _).le) 1


lemma cutoff_index_bound {N : ℕ} {v : ℝ} (hv : 1 ≤ v) {n : ℤ}
    (hcut : v ^ 2 * (n : ℝ) ^ 2 ≤ N) : n.natAbs ≤ Nat.sqrt N := by
  have hv2 : 1 ≤ v ^ 2 := by nlinarith
  have hnreal : (n : ℝ) ^ 2 ≤ N := by
    have hh := mul_le_mul_of_nonneg_right hv2 (sq_nonneg (n : ℝ))
    nlinarith
  have hnInt : n ^ 2 ≤ (N : ℤ) := by exact_mod_cast hnreal
  have hnNat : n.natAbs ^ 2 ≤ N := by
    have hh : (n.natAbs : ℤ) ^ 2 ≤ N := by rwa [Int.natAbs_sq]
    exact_mod_cast hh
  exact Nat.le_sqrt'.mpr hnNat

lemma kernel_neg (H θ x : ℝ) : kernel H θ (-x) = kernel H θ x := by
  simp only [kernel_eq, Complex.ofReal_neg, neg_sq]

lemma cutoffKernel_neg (H θ v N : ℝ) (n : ℤ) :
    cutoffKernel H θ v N (-n) = cutoffKernel H θ v N n := by
  simp [cutoffKernel, mul_neg, kernel_neg]

lemma cutoffKernel_zero (H θ v N : ℝ) : cutoffKernel H θ v N 0 = 0 := by
  simp [cutoffKernel]

/-- The infinite-looking cutoff is an actual finite sum. -/
lemma cutoffKernel_tsum_nat {N : ℕ} {v : ℝ} (hv : 1 ≤ v) (H θ : ℝ) :
    (∑' n : ℕ, cutoffKernel H θ v N n) =
      ∑ n ∈ Finset.Icc 1 (Nat.sqrt N), cutoffKernel H θ v N n := by
  classical
  apply tsum_eq_sum
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    exact cutoffKernel_zero H θ v N
  · unfold cutoffKernel
    split_ifs with hc
    · exfalso
      apply hn
      apply Finset.mem_Icc.mpr
      exact ⟨by omega, by simpa using cutoff_index_bound hv hc.2⟩
    · rfl

/-- Pairing positive and negative integers gives the factor two used when
collecting the square frequencies. -/
theorem cutoffKernel_tsum_finite {N : ℕ} {H v : ℝ} (hH : 0 < H) (hv : 1 ≤ v) (θ : ℝ) :
    (∑' n : ℤ, cutoffKernel H θ v N n) =
      2 * ∑ n ∈ Finset.Icc 1 (Nat.sqrt N), cutoffKernel H θ v N n := by
  have hv0 : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hs := cutoffKernel_summable hH hv0 θ N
  have hnat := hs.comp_injective (Nat.cast_injective : Function.Injective ((↑) : ℕ → ℤ))
  have hneg : Summable (fun n : ℕ => cutoffKernel H θ v N (-(n : ℤ))) := by
    simpa only [cutoffKernel_neg] using hnat
  rw [hnat.tsum_of_nat_of_neg hneg]
  simp_rw [cutoffKernel_neg]
  rw [cutoffKernel_zero, sub_zero, cutoffKernel_tsum_nat hv]
  ring

lemma kernel_re (H θ x : ℝ) :
    (kernel H θ x).re =
      Real.exp (-x ^ 2 / H ^ 2) * Real.cos (2 * Real.pi * θ * x ^ 2) := by
  unfold kernel
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have heq : (2 * Real.pi * Complex.I * θ * (x : ℂ) ^ 2 : ℂ) =
      ((2 * Real.pi * θ * x ^ 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.exp_ofReal_mul_I_re]

/-- Exact finite cosine expression for the real part of one truncated dilation. -/
theorem cutoffKernel_real_finite {N : ℕ} {H v : ℝ} (hH : 0 < H) (hv : 1 ≤ v) (θ : ℝ) :
    (∑' n : ℤ, cutoffKernel H θ v N n).re =
      2 * ∑ n ∈ Finset.Icc 1 (Nat.sqrt N),
        if v ^ 2 * (n : ℝ) ^ 2 ≤ N then
          Real.exp (-(v * n) ^ 2 / H ^ 2) * Real.cos (2 * Real.pi * θ * (v * n) ^ 2)
        else 0 := by
  rw [cutoffKernel_tsum_finite hH hv]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (n : ℤ) ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp only [cutoffKernel, hn0, ne_eq, not_false_eq_true, true_and, Int.cast_natCast]
  split_ifs <;> simp [kernel_re]


lemma cutoff_error_factor {H v : ℝ} (hH : 0 < H) (hv : 0 < v) :
    Real.sqrt (Real.pi / (v ^ 2 / (2 * H ^ 2))) = Real.sqrt (2 * Real.pi) * H / v := by
  have heq : Real.pi / (v ^ 2 / (2 * H ^ 2)) = 2 * Real.pi * (H / v) ^ 2 := by
    field_simp
    ring
  rw [heq, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
    Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hH hv)]
  ring

/-- The cutoff error in the exact form used for weighted dilation sums. -/
theorem gaussian_cutoff_error_explicit {H v : ℝ} (hH : 0 < H) (hv : 0 < v) (θ N : ℝ) :
    ‖(∑' n : ℤ, kernel H θ (v * n)) - ∑' n : ℤ, cutoffKernel H θ v N n‖ ≤
      1 + Real.exp (-N / (2 * H ^ 2)) * (1 + Real.sqrt (2 * Real.pi) * H / v) := by
  simpa only [cutoff_error_factor hH hv] using gaussian_cutoff_error hH hv θ N

/-- For integral dilations the surviving frequency is exactly `m=v*n`,
and the cutoff is exactly `m≤floor(sqrt N)`. -/
theorem cutoffKernel_tsum_finite_nat {N v : ℕ} {H : ℝ} (hH : 0 < H)
    (hv : 1 ≤ v) (θ : ℝ) :
    (∑' n : ℤ, cutoffKernel H θ v N n) =
      2 * ∑ n ∈ Finset.Icc 1 (Nat.sqrt N),
        if v * n ≤ Nat.sqrt N then kernel H θ (v * n : ℕ) else 0 := by
  rw [cutoffKernel_tsum_finite hH (by exact_mod_cast hv)]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (n : ℤ) ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  have hcond : ((v : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ (N : ℝ)) ↔ v * n ≤ Nat.sqrt N := by
    rw [← mul_pow]
    exact_mod_cast (Nat.le_sqrt'.symm : (v * n) ^ 2 ≤ N ↔ v * n ≤ Nat.sqrt N)
  simp only [cutoffKernel, hn0, ne_eq, not_false_eq_true, true_and,
    Int.cast_natCast, hcond, Nat.cast_mul]


/-- The external factor `v` cancels the Gaussian change-of-variables factor. -/
theorem scaled_gaussian_main_term {H v : ℝ} (hH : 0 < H) (hv : 0 < v) (η : ℝ) :
    (v : ℂ) * (Real.pi / scaledCoefficient H η v : ℂ) ^ (1 / 2 : ℂ) =
      oscillatoryIntegral H η := by
  rw [scaledCoefficient, mul_comm ((v : ℂ) ^ 2),
    gaussian_amplitude_scale (coefficient_re_pos hH η) hv,
    ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv.ne'), one_mul,
    integral_formula hH]

end
end Squares.Gaussian
