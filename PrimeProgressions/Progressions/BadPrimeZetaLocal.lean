import Progressions.BadPrimeExact

/-! Comparison with a quotient of three local zeta factors.
At primes dividing the primorial we retain the factor 1 - 1/p in the numerator. -/

open Finset Real PrimeLattice.IndependentBases

noncomputable section
namespace Progressions.Selberg


open PrimeBounds
variable {p : ℕ} {a c : ℂ}

theorem norm_shiftPower (hp : p.Prime) (z : ℂ) :
    ‖shiftPower p z‖ = (p:ℝ)^(-z.re) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [shiftPower,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos h,Complex.neg_re]

theorem shiftPower_bound (hp : p.Prime) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖shiftPower p z‖ ≤ 1 := by
  rw [norm_shiftPower hp]
  exact rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) (neg_nonpos.mpr hz)

theorem norm_one_sub_le_two (ha : ‖a‖ ≤ 1) : ‖1-a‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_one]
  linarith

theorem shiftPower_near_one (hp : p.Prime) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖1 - shiftPower p z‖ ≤ 2 * ‖z‖ * log (p:ℝ) := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  by_cases he : ‖z‖ * log p ≤ 1
  · have hm : ‖Complex.log (p:ℂ) * -z‖ = ‖z‖ * log p := by
      rw [norm_mul,norm_neg,← Complex.ofReal_natCast,← Complex.ofReal_log (by linarith),
        Complex.norm_real,norm_eq_abs,abs_of_nonneg (log_nonneg h),mul_comm]
    rw [norm_sub_rev,shiftPower,Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne_zero),
      mul_assoc,← hm]
    exact Complex.norm_exp_sub_one_le (hm.trans_le he)
  exact (norm_one_sub_le_two (shiftPower_bound hp hz)).trans (by linarith)

theorem norm_div_prime (hp : p.Prime) (ha : ‖a‖ ≤ 1) : ‖a / p‖ ≤ 1/2 := by
  rw [norm_div,Complex.norm_natCast,div_eq_mul_inv]
  exact (mul_le_of_le_one_left (by positivity) ha).trans (inv_prime_le_half hp)

theorem eulerDen_lower (hp : p.Prime) (ha : ‖a‖ ≤ 1) : 1/2 ≤ ‖1 - a / p‖ := by
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_one]
  linarith [norm_div_prime hp ha]

theorem eulerDen_ne (hp : p.Prime) (ha : ‖a‖ ≤ 1) : 1 - a / p ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith [eulerDen_lower hp ha])

theorem eulerDen_inv (hp : p.Prime) (ha : ‖a‖ ≤ 1) : ‖(1 - a / p)⁻¹‖ ≤ 2 := by
  rw [norm_inv,inv_le_iff_one_le_mul₀ (by linarith [eulerDen_lower hp ha])]
  linarith [eulerDen_lower hp ha]

theorem norm_ac (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ‖a*c‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ ha (norm_nonneg _) hc

theorem ζLocal_ne (hp : p.Prime) (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ζLocal p a c ≠ 0 :=
  div_ne_zero (mul_ne_zero (eulerDen_ne hp ha) (eulerDen_ne hp hc))
    (eulerDen_ne hp (norm_ac ha hc))

theorem ζLocal_inv (hp : p.Prime) (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖(ζLocal p a c)⁻¹‖ ≤ 8 := by
  rw [ζLocal,inv_div,div_eq_mul_inv,mul_inv,norm_mul,norm_mul]
  have hd := norm_one_sub_le_two ((norm_div_prime hp (norm_ac ha hc)).trans (by norm_num))
  calc
    _ ≤ (2:ℝ)*(2*2) := by gcongr <;> first | exact hd | exact eulerDen_inv hp ha | exact eulerDen_inv hp hc
    _ = 8 := by norm_num

theorem norm_linearTerm (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ‖linearTerm a c‖ ≤ 3 := by
  apply (norm_sub_le _ _).trans
  linear_combination (norm_sub_le (a*c) a) + norm_ac ha hc + ha + hc

theorem ζLocal_second (hp : p.Prime) (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖ζLocal p a c - (1 + linearTerm a c * (p:ℂ)⁻¹)‖ ≤ 8 * ((p:ℝ)⁻¹)^2 := by
  have hid : ζLocal p a c - (1 + linearTerm a c * (p:ℂ)⁻¹) =
      a*c*(1 + linearTerm a c)*((p:ℂ)⁻¹)^2*(1 - a*c/p)⁻¹ := by
    rw [ζLocal,div_sub' (eulerDen_ne hp (norm_ac ha hc)),linearTerm]
    simp only [div_eq_mul_inv]
    ring
  rw [hid,norm_mul,norm_mul,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  have h : ‖1+linearTerm a c‖ ≤ 4 := by
    apply (norm_add_le _ _).trans
    rw [norm_one]
    linarith [norm_linearTerm ha hc]
  calc
    _ ≤ 1*4*((p:ℝ)⁻¹)^2*2 := by gcongr <;> first | exact h | exact norm_ac ha hc | exact eulerDen_inv hp (norm_ac ha hc)
    _ = _ := by ring

theorem ζLocal_first (hp : p.Prime) (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖ζLocal p a c - 1‖ ≤ 8 * (p:ℝ)⁻¹ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (1 + linearTerm a c * (p:ℂ)⁻¹) _).trans
  rw [add_sub_cancel_left,norm_mul,norm_inv,Complex.norm_natCast]
  have h := inv_prime_le_half hp
  have h' : (0:ℝ) ≤ (p:ℝ)⁻¹ := by positivity
  nlinarith [ζLocal_second hp ha hc,norm_linearTerm ha hc]

theorem ζLocal_small (hp : p.Prime) (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖(1 - (p:ℂ)⁻¹) / ζLocal p a c - 1‖ ≤ 32 * ‖1-a‖ * (p:ℝ)⁻¹ := by
  have hid : ζLocal p a c - (1 - (p:ℂ)⁻¹) =
      (1-a)*(1-c)*(p:ℂ)⁻¹*(1 - a*c/p)⁻¹ := by
    rw [ζLocal,div_sub' (eulerDen_ne hp (norm_ac ha hc))]
    simp only [div_eq_mul_inv]
    ring
  rw [div_sub' (ζLocal_ne hp ha hc),mul_one,div_eq_mul_inv,norm_mul,norm_sub_rev,hid,
    norm_mul,norm_mul,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ ‖1-a‖*2*(p:ℝ)⁻¹*2*8 := by
      gcongr
      · exact norm_one_sub_le_two hc
      · exact eulerDen_inv hp (norm_ac ha hc)
      · exact ζLocal_inv hp ha hc
    _ = _ := by ring

end Progressions.Selberg
