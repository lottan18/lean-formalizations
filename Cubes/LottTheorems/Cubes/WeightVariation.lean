import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Variation of the oscillating weight, Lemma 4.2

We write the weight in the scaled variable t/X to make its derivative bounds
uniform on the unit interval. -/

namespace LottTheorems.Cubes
noncomputable section

/-- The weight in Section 4, written in the variable t/X. -/
def smoothCubicWeight (X t : ℝ) : ℝ :=
  6 / X * ((t / X)^2 - (t / X)^5)

theorem smoothCubicWeight_eq (X t : ℝ) (hX : 0 < X) :
    smoothCubicWeight X t = 6*t^2/X^3*(1-t^3/X^3) := by
  unfold smoothCubicWeight
  field_simp

/-- The complex weight H(t) from the proof of Lemma 4.2. -/
def oscillatingWeight (X β t : ℝ) : ℂ :=
  (smoothCubicWeight X t : ℂ) * Complex.exp (((2*Real.pi*β*t^3 : ℝ) : ℂ)*Complex.I)

private def weightSlope (X t : ℝ) := 6/X^2 * (2*(t/X) - 5*(t/X)^4)
private def phaseSlope (β t : ℝ) := 6*Real.pi*β*t^2
private def unitPhase (β t : ℝ) := Complex.exp (((2*Real.pi*β*t^3 : ℝ) : ℂ)*Complex.I)

private theorem weight_deriv (X t : ℝ) :
    HasDerivAt (smoothCubicWeight X) (weightSlope X t) t := by
  by_cases hX : X = 0
  · subst X
    have hz : smoothCubicWeight 0 = fun _ => 0 := funext fun x => by simp [smoothCubicWeight]
    rw [hz]
    simpa [weightSlope] using hasDerivAt_const t (0 : ℝ)
  · have hu := (hasDerivAt_id t).div_const X
    convert (((hu.pow 2).sub (hu.pow 5)).const_mul (6/X)) using 1 <;>
      first | rfl | (simp [weightSlope]; field_simp)

private theorem unitPhase_deriv (β t : ℝ) :
    HasDerivAt (unitPhase β) (unitPhase β t * ((phaseSlope β t : ℂ)*Complex.I)) t := by
  have hu : HasDerivAt (fun x : ℝ ↦ 2*Real.pi*β*x^3) (phaseSlope β t) t := by
    convert (((hasDerivAt_id t).pow 3).const_mul (2*Real.pi*β)) using 1 <;>
      first | rfl | (simp [phaseSlope]; ring)
  exact (hu.ofReal_comp.mul_const Complex.I).cexp

private theorem oscillating_deriv (X β t : ℝ) :
    HasDerivAt (oscillatingWeight X β)
      ((weightSlope X t : ℂ)*unitPhase β t +
       (smoothCubicWeight X t : ℂ)*(unitPhase β t*((phaseSlope β t : ℂ)*Complex.I))) t :=
  (weight_deriv X t).ofReal_comp.mul (unitPhase_deriv β t)

/-- Explicit pointwise bounds for the real weight and its derivative on [0,X]. -/
theorem smoothCubicWeight_bounds {X t : ℝ} (hX : 0 < X) (ht : t ∈ Set.Icc 0 X) :
    |smoothCubicWeight X t| ≤ 6/X ∧ |deriv (smoothCubicWeight X) t| ≤ 42/X^2 := by
  let u := t/X
  have hu0 : 0 ≤ u := div_nonneg ht.1 hX.le
  have hu1 : u ≤ 1 := (div_le_one hX).mpr ht.2
  have h2 : u^2 ≤ 1 := pow_le_one₀ hu0 hu1
  have h4 : u^4 ≤ 1 := pow_le_one₀ hu0 hu1
  have h5 : u^5 ≤ u^2 := pow_le_pow_of_le_one hu0 hu1 (by decide : 2 ≤ 5)
  have h0 := pow_nonneg hu0 4
  have h3 : 6/X^2*(7:ℝ) = 42/X^2 := by ring
  rw [(weight_deriv X t).deriv]
  change |6/X*(u^2-u^5)| ≤ 6/X ∧ |6/X^2*(2*u-5*u^4)| ≤ 42/X^2
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 6/X from by positivity),
    abs_of_nonneg (show 0 ≤ 6/X^2 from by positivity), abs_of_nonneg (sub_nonneg.mpr h5)]
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (by linarith [pow_nonneg hu0 5] : u^2-u^5 ≤ 1) (by positivity : 0 ≤ 6/X)
  · rw [← h3]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

/-- The derivative of H is bounded uniformly on [0,X]. -/
theorem oscillatingWeight_deriv_bound {X : ℝ} (hX : 0 < X) (β t : ℝ)
    (ht : t ∈ Set.Icc 0 X) :
    ‖deriv (oscillatingWeight X β) t‖ ≤ 42/X^2 + 36*Real.pi* |β| *X := by
  obtain ⟨hh, hd⟩ := smoothCubicWeight_bounds hX ht
  rw [(weight_deriv X t).deriv] at hd
  have hup : ‖unitPhase β t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hβ : |phaseSlope β t| = 6*Real.pi* |β| *t^2 := by
    simp [phaseSlope, abs_mul, abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (sq_nonneg t)]
  have hs : |phaseSlope β t| ≤ 6*Real.pi* |β| *X^2 := by
    rw [hβ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) (by positivity)
  rw [(oscillating_deriv X β t).deriv]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, hup, mul_one, one_mul]
  refine add_le_add hd ?_
  calc
    _ ≤ (6/X)*(6*Real.pi* |β| *X^2) := mul_le_mul hh hs (abs_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

theorem differentiable_oscillatingWeight (X β : ℝ) : Differentiable ℝ (oscillatingWeight X β) :=
  fun t => (oscillating_deriv X β t).differentiableAt

theorem continuous_deriv_oscillatingWeight (X β : ℝ) :
    Continuous (deriv (oscillatingWeight X β)) := by
  have hfun : deriv (oscillatingWeight X β) = fun t =>
      (weightSlope X t : ℂ)*unitPhase β t +
       (smoothCubicWeight X t : ℂ)*(unitPhase β t*((phaseSlope β t : ℂ)*Complex.I)) :=
    funext fun t => (oscillating_deriv X β t).deriv
  rw [hfun]
  unfold weightSlope unitPhase smoothCubicWeight phaseSlope
  fun_prop

/-- The variation estimate used in partial summation, with numerical constants. -/
theorem integral_norm_deriv_oscillatingWeight {X : ℝ} (hX : 0 < X) (β : ℝ) :
    (∫ t in (0:ℝ)..X, ‖deriv (oscillatingWeight X β) t‖) ≤ 42/X + 36*Real.pi* |β| *X^2 := by
  have hc := (continuous_deriv_oscillatingWeight X β).norm
  calc
    _ ≤ ∫ _t in (0:ℝ)..X, 42/X^2 + 36*Real.pi* |β| *X :=
      intervalIntegral.integral_mono_on hX.le (hc.intervalIntegrable ..)
        (continuous_const.intervalIntegrable ..) (oscillatingWeight_deriv_bound hX β)
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [sub_zero, smul_eq_mul]; field_simp

@[simp] theorem oscillatingWeight_zero (X β : ℝ) : oscillatingWeight X β 0 = 0 := by
  simp [oscillatingWeight, smoothCubicWeight]

@[simp] theorem oscillatingWeight_endpoint {X : ℝ} (hX : 0 < X) (β : ℝ) :
    oscillatingWeight X β X = 0 := by simp [oscillatingWeight, smoothCubicWeight, hX.ne']

end
end LottTheorems.Cubes
