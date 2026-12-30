import GroupIntersective.Density

/-! Section 5, equations (5.4)–(5.10). A running total in logarithms
encodes the products of the length losses and the common differences. -/
noncomputable section
open Real
namespace GroupIntersective

namespace Constants

def rate (K : Constants) := (K.cost + log 2) / K.gain

theorem rate_pos (K : Constants) : 0 < K.rate :=
  div_pos (add_pos K.cost_pos (log_pos (by norm_num))) K.gain_pos

theorem choose_c (K : Constants) :
    ∃ c : ℝ, 0 < c ∧ c ≤ K.c ∧ c*K.cost ≤ K.gain ∧ K.rate*c ≤ 1/2 := by
  have hc := K.hc
  have hg := K.gain_pos
  have hD := K.cost_pos
  have hr := K.rate_pos
  let c := min K.c (min (K.gain/K.cost) ((1/2)/K.rate))
  refine ⟨c,by unfold c; positivity,min_le_left _ _,?_,?_⟩
  · exact (le_div_iff₀ hD).mp ((min_le_right _ _).trans (min_le_left _ _))
  · exact (le_div_iff₀' hr).mp ((min_le_right _ _).trans (min_le_right _ _))

end Constants

/-- U = log X₀, a = α₀. The last inequality is the contradiction
hypothesis (5.4). -/
structure Start (K : Constants) (ε c U a : ℝ) : Prop where
  he : 0 < ε
  hc : 0 < c
  hc' : c ≤ K.c
  hcost : c*K.cost ≤ K.gain
  hr : K.rate*c ≤ 1/2
  hu : 2 ≤ U
  ha : 0 < a
  initial : exp (-c * U^(exponent ε)) < a

namespace Start
variable {K : Constants} {ε c U a : ℝ} (H : Start K ε c U a)

def budget (K : Constants) (U a β : ℝ) := K.rate * U^((1:ℝ)/2) * (log β - log a)

include H

/-- The summed bound in (5.8), also paying for the factors of two
appearing in the estimate for the product of the q's. -/
theorem budget_bound {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1) :
    budget K U a β ≤ U^(modulusExponent ε)/2 := by
  have hu : 0 < U := by linarith [H.hu]
  have h₁ := (lt_log_iff_exp_lt H.ha).mpr H.initial
  have h₂ := log_nonpos hb.le hb'
  have hr := K.rate_pos
  calc
    _ ≤ K.rate * U^((1:ℝ)/2) * (c * U^(exponent ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = K.rate * c * U^(modulusExponent ε) := by
      rw [modulusExponent_eq H.he,rpow_add hu]
      ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right H.hr (show 0 ≤ U^modulusExponent ε by positivity)]

/-- Equations (5.9) and (5.10). A surviving interval is at least the
square root of the original one and the modulus stays in range. -/
theorem window {β Y : ℝ} (hb : 0 < β) (hb' : β ≤ 1)
    (hy : U - log Y ≤ budget K U a β) :
    U/2 ≤ log Y ∧ budget K U a β ≤ (log Y)^modulusExponent ε := by
  have hu : 1 ≤ U := by linarith [H.hu]
  have hp : 0 < U := by linarith
  have hbnd := H.budget_bound hb hb'
  have hro := exponent_bounds H.he
  have h₁ : 0 ≤ modulusExponent ε := by rw [modulusExponent_eq H.he]; linarith
  have h₂ : modulusExponent ε ≤ 1 := by rw [modulusExponent_eq H.he]; linarith
  have hz := (rpow_le_rpow_of_exponent_le hu h₂).trans_eq (rpow_one U)
  have hly : U/2 ≤ log Y := by linarith
  refine ⟨hly,hbnd.trans ?_⟩
  calc
    U^modulusExponent ε / 2 ≤ (U/2)^modulusExponent ε := by
      rw [div_rpow hp.le (by norm_num)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h₂).trans_eq (rpow_one _))
    _ ≤ _ := rpow_le_rpow (by positivity) hly h₁

/-- Add the new term to the sum in (5.8). Each increment pays for
both log(X/Y) and the extra log 2 used in the denominator estimate. -/
theorem add_loss {X Y α β : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hX : 1 ≤ log X) (hxu : log X ≤ U) (ha : 0 < α) (hu : α ≤ 1)
    (hl : exp (-K.c * F ε X) < α) (h : Increment K ε X Y α β) :
    log α + K.gain ≤ log β ∧
      budget K U a α + (log 2 + log X - log Y) ≤ budget K U a β := by
  obtain ⟨j,hj,hlen,hgain⟩ := K.increment_logs H.he hX hx hy ha hu hl h
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hg := K.gain_pos
  have hd := K.cost_pos
  have hr := K.rate_pos
  have hU : 1 ≤ U := hX.trans hxu
  have hs : 1 ≤ U^((1:ℝ)/2) := Real.one_le_rpow hU (by norm_num)
  have hu' : 0 < U := by linarith
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlen' := hlen.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith : 0 ≤ log X) hxu
      (by norm_num : (0:ℝ) ≤ 1/2)) hd.le) (by positivity))
  refine ⟨(add_le_add le_rfl (le_mul_of_one_le_right hg.le hj')).trans hgain,?_⟩
  have ht : log 2 ≤ log 2 * (U^((1:ℝ)/2) * j) :=
    le_mul_of_one_le_right hl2.le (one_le_mul_of_one_le_of_one_le hs hj')
  have h₁ := mul_le_mul_of_nonneg_left hgain (by positivity : 0 ≤ K.rate * U^((1:ℝ)/2))
  have h₂ : K.rate*K.gain = K.cost + log 2 := div_mul_cancel₀ _ hg.ne'
  have h₃ := congrArg (fun r : ℝ => r*U^((1:ℝ)/2)*j) h₂
  unfold budget
  linarith only [h₁,h₃,ht,hlen']

end Start
end GroupIntersective
