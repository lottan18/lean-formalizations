import Progressions.BadPrimeProduct
import Progressions.EulerZetaBound

/-! The factors at primes dividing W. -/
open Finset Real Filter
open scoped Topology
noncomputable section
namespace Progressions.Selberg
open PrimeBounds

def smallAdjust (w : ℕ) (x y : ℂ) :=
  ∏ p ∈ smallPrimes w, (1 - (p:ℂ)⁻¹) / ζLocal p (shiftPower p x) (shiftPower p y)


variable {w : ℕ} {x y : ℂ} {ρ u : ℝ}

def adjustmentMass (w : ℕ) (x : ℂ) :=
  ∑ p ∈ smallPrimes w, 32 * ‖1-shiftPower p x‖ * (p:ℝ)⁻¹

lemma adjustmentMass_nonneg (w : ℕ) (x : ℂ) : 0 ≤ adjustmentMass w x :=
  sum_nonneg fun _ _ => by positivity

lemma adjustmentMass_le (hw : 2 ≤ (w:ℝ)) (hx : 0 ≤ x.re) :
    adjustmentMass w x ≤ 128 * ‖x‖ * log w := by
  calc
    _ ≤ (64 * ‖x‖) * ∑ p ∈ smallPrimes w, log (p:ℝ) / p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (shiftPower_near_one (mem_smallPrimes.mp hp).1 hx) (by norm_num : (0:ℝ) ≤ 32))
        (by positivity : 0 ≤ (p:ℝ)⁻¹))
      rw [div_eq_mul_inv]
      exact le_of_eq (by ring)
    _ ≤ 64 * ‖x‖ * (2 * log w) :=
      mul_le_mul_of_nonneg_left (weighted_prime_sum hw) (by positivity)
    _ = _ := by ring

lemma adjustment_exp_le (hw : 2 ≤ (w:ℝ)) (hx : 0 ≤ x.re) :
    exp (adjustmentMass w x) ≤ (mertensConstant * log w)^64 := by
  have he : adjustmentMass w x ≤ (64:ℕ) * BadPrime.mass (smallPrimes w) := by
    rw [BadPrime.mass,mul_sum]
    refine sum_le_sum fun p hp => ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h := norm_one_sub_le_two (shiftPower_bound (mem_smallPrimes.mp hp).1 hx)
    norm_num
    linarith
  apply (exp_le_exp.mpr he).trans
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le
    (BadPrime.exp_mass_le (Subset.refl _) hw) _

theorem smallAdjust_error (hw : 2 ≤ (w:ℝ)) (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) :
    ‖smallAdjust w x y - 1‖ ≤ 128 * mertensConstant^64 * ‖x‖ * (log w)^65 := by
  have he : ‖smallAdjust w x y - 1‖ + 1 ≤ exp (adjustmentMass w x) :=
    norm_prod_error _ fun p hp => ζLocal_small (mem_smallPrimes.mp hp).1
      (shiftPower_bound (mem_smallPrimes.mp hp).1 hx)
      (shiftPower_bound (mem_smallPrimes.mp hp).1 hy)
  have hh := BadPrime.exp_increment 0 (adjustmentMass w x)
  rw [zero_add,exp_zero] at hh
  apply (le_sub_iff_add_le.mpr he).trans
  apply hh.trans
  apply le_trans (mul_le_mul (adjustmentMass_le hw hx) (adjustment_exp_le hw hx)
    (exp_pos _).le ((adjustmentMass_nonneg _ _).trans (adjustmentMass_le hw hx)))
  rw [mul_pow,pow_succ _ 64]
  exact le_of_eq (by ring)


def smallScale (ρ u : ℝ) (X : ℕ) :=
  log (level ρ X) ^ 65 / log ((size ρ X : ℝ)^u)

lemma smallScale_zero (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hu : 0 < u) :
    Tendsto (smallScale ρ u) atTop (𝓝 0) := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h := (isLittleO_log_rpow_rpow_atTop ((65:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)).def
    (show 0 < ε*u/4 by positivity)
  filter_upwards [hlog.eventually h, (tendsto_log_atTop.comp hlog).eventually
    (eventually_gt_atTop 1), log_large 1, size_sq hρ hρ', eventually_gt_atTop 1,
    (BadPrime.level_large hρ).eventually (eventually_ge_atTop 2),
    (size_large hρ hρ').eventually (eventually_gt_atTop 1)] with X hh hx hl hs hX hw hN
  change 1 < log (log X) at hx
  have hg : 0 < log X := by linarith
  have hN' : (1:ℝ) < size ρ X := by exact_mod_cast hN
  have hw' : (1:ℝ) ≤ level ρ X := by exact_mod_cast (show 1 ≤ level ρ X by omega)
  have hw'' : (level ρ X : ℝ) ≤ log X :=
    ((Nat.floor_le (mul_pos hρ (log_pos hx)).le).trans
      (mul_le_of_le_one_left (log_pos hx).le hρ')).trans
      ((log_le_self (log_pos hl).le).trans (log_le_self hg.le))
  have hll := log_pos hN'
  simp only [Function.comp_apply,rpow_natCast,rpow_one,Real.norm_eq_abs,
    abs_of_nonneg hg.le, abs_of_nonneg (pow_nonneg (log_pos hl).le 65)] at hh
  rw [dist_zero_right,smallScale,Real.norm_eq_abs,log_rpow (by linarith),
    abs_of_nonneg (div_nonneg (pow_nonneg (log_nonneg hw') _) (by positivity)),
    div_lt_iff₀ (by positivity)]
  refine ((pow_le_pow_left₀ (log_nonneg hw')
    (log_le_log (by linarith) hw'') 65).trans hh).trans_lt ?_
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (size_log hX hs)
    (by positivity : 0 ≤ ε*u/4))
  nlinarith [show 0 < ε * u * log (size ρ X) by positivity]

def smallCost := 128 * mertensConstant^64

lemma smallAdjust_deviation (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, ∀ v : ℝ × ℝ,
      ‖smallAdjust (level ρ X) (z ((size ρ X : ℝ)^u) v.1)
        (z ((size ρ X : ℝ)^u) v.2) - 1‖ ≤ smallCost * ‖freq v.1‖ * smallScale ρ u X := by
  filter_upwards [(BadPrime.level_large hρ).eventually (eventually_ge_atTop 2),
    (size_large hρ hρ').eventually (eventually_gt_atTop 1)] with X hw hn
  intro v
  have hn' : (1:ℝ) < size ρ X := by exact_mod_cast hn
  have hl := log_pos (one_lt_rpow hn' hu)
  have hz (t : ℝ) : 0 ≤ (z ((size ρ X : ℝ)^u) t).re := by rw [z_re]; positivity
  apply (smallAdjust_error (by exact_mod_cast hw) (hz _) (hz _)).trans
  rw [z,norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos hl,smallCost,smallScale]
  exact le_of_eq (by ring)


theorem smallAdjust_limit (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hu : 0 < u) (v : ℝ × ℝ) :
    Tendsto (fun X : ℕ => smallAdjust (level ρ X) (z ((size ρ X : ℝ)^u) v.1)
      (z ((size ρ X : ℝ)^u) v.2)) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hl := (smallScale_zero hρ hρ' hu).const_mul (smallCost * ‖freq v.1‖)
  rw [mul_zero] at hl
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((smallAdjust_deviation hρ hρ' hu).mono fun _ h => h v) hl

theorem smallAdjust_bound (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hu : 0 < u) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ v : ℝ × ℝ,
      ‖smallAdjust (level ρ X) (z ((size ρ X : ℝ)^u) v.1) (z ((size ρ X : ℝ)^u) v.2)‖ ≤
        A * (1+‖v.1‖) := by
  have hc : 0 < smallCost := by unfold smallCost; have := mertensConstant_pos; positivity
  refine ⟨1 + smallCost * (1+2*π),by positivity,?_⟩
  filter_upwards [smallAdjust_deviation hρ hρ' hu,(smallScale_zero hρ hρ' hu).eventually_lt_const
    (by norm_num : (0:ℝ) < 1)] with X h hh
  intro v
  have he := (h v).trans (mul_le_of_le_one_right (by positivity) hh.le)
  have hf := he.trans (mul_le_mul_of_nonneg_left (freq_bound v.1) hc.le)
  have hg := (norm_sub_norm_le _ (1:ℂ)).trans hf
  rw [norm_one] at hg
  nlinarith [norm_nonneg v.1]

end Progressions.Selberg
