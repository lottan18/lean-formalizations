import Progressions.BadPrimeZeta

/-! An estimate uniform on the vertical lines Re z, Re z' ≥ δ, for
replacing a finite product by three shifted zeta functions. -/

open Finset Real PrimeLattice.IndependentBases

noncomputable section
namespace Progressions.Selberg


open PrimeBounds Filter
open scoped Topology
variable {p : ℕ} {x y : ℂ} {δ Z : ℝ}

def pairLocal (x y : ℂ) (p : ℕ) :=
  ζLocal p (shiftPower p x) (shiftPower p y)

def pairLimit (x y : ℂ) :=
  riemannZeta (1 + (x+y)) / (riemannZeta (1+x)*riemannZeta (1+y))

def pairPartial (x y : ℂ) (Z : ℝ) :=
  ∏ p ∈ smallPrimes Z, pairLocal x y p

theorem pairLocal_ne (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) (hp : p.Prime) :
    pairLocal x y p ≠ 0 :=
  ζLocal_ne hp (shiftPower_bound hp hx) (shiftPower_bound hp hy)

theorem shiftPower_add (hp : p.Prime) (x y : ℂ) :
    shiftPower p (x+y) = shiftPower p x * shiftPower p y := by
  rw [shiftPower,neg_add,Complex.cpow_add _ _ (by exact_mod_cast hp.ne_zero)]
  rfl

theorem shifted_div (hp : p.Prime) (x : ℂ) :
    (p:ℂ)^(-(1+x)) = shiftPower p x / p := by
  change shiftPower p (1+x) = _
  rw [shiftPower_add hp,shiftPower,Complex.cpow_neg,Complex.cpow_one,div_eq_mul_inv,mul_comm]

theorem pairPartial_eq (x y : ℂ) (Z : ℝ) :
    pairPartial x y Z =
      zetaPartial (1+(x+y)) Z / (zetaPartial (1+x) Z * zetaPartial (1+y) Z) := by
  rw [pairPartial,zetaPartial,zetaPartial,zetaPartial,← prod_mul_distrib,← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have h := (mem_smallPrimes.mp hp).1
  rw [shifted_div h,shifted_div h,shifted_div h,shiftPower_add h,← mul_inv,inv_div_inv]
  rfl

theorem pairPartial_limit (hx : 0 < x.re) (hy : 0 < y.re) :
    Tendsto (fun n : ℕ => pairPartial x y n) atTop (𝓝 (pairLimit x y)) := by
  have h₁ : 1 < (1+x).re := by simp [hx]
  have h₂ : 1 < (1+y).re := by simp [hy]
  have h₃ : 1 < (1+(x+y)).re := by simpa using add_pos hx hy
  simp_rw [pairPartial_eq]
  exact (zetaPartial_limit h₃).div ((zetaPartial_limit h₁).mul (zetaPartial_limit h₂))
    (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re h₁) (riemannZeta_ne_zero_of_one_lt_re h₂))

theorem pairLimit_ne (hx : 0 < x.re) (hy : 0 < y.re) : pairLimit x y ≠ 0 :=
  div_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by simpa using add_pos hx hy))
    (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by simp [hx]))
      (riemannZeta_ne_zero_of_one_lt_re (by simp [hy])))

theorem euler_sum (hδ : 0 < δ) (U : ℝ) :
    ∑ p ∈ smallPrimes U, (p:ℝ)^(-1-δ) ≤ 1/δ := by
  apply le_of_add_le_add_right (a := (1:ℝ))
  rw [add_comm (1/δ)]
  apply (Real.add_one_le_exp _).trans
  rw [exp_sum]
  apply le_trans _ (euler_shifted U hδ)
  apply prod_le_prod (fun _ _ => (exp_pos _).le)
  intro p hp
  have hpr := (mem_smallPrimes.mp hp).1
  have h1 : (p:ℝ)^(-1-δ) < 1 :=
    rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (by linarith)
  rw [le_inv_comm₀ (exp_pos _) (sub_pos.mpr h1),← exp_neg]
  linarith [Real.add_one_le_exp (-((p:ℝ)^(-1-δ)))]

theorem euler_sum_tail (hδ : 0 < δ) (hZ : 0 < Z) (U : ℝ) :
    ∑ p ∈ smallPrimes U \ smallPrimes Z, (p:ℝ)^(-1-δ) ≤ Z^(-δ/2)*(2/δ) := by
  have h := euler_sum (half_pos hδ) U
  rw [show 1 / (δ/2) = 2 / δ by ring] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Z^(-δ/2)))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show smallPrimes U \ smallPrimes Z ⊆ smallPrimes U from sdiff_subset) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  have hpr := (mem_smallPrimes.mp hp).1
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  have hle : Z ≤ p := le_of_not_ge fun h => hp' (mem_smallPrimes.mpr ⟨hpr,h⟩)
  rw [show -1-δ = -δ/2 + (-1-δ/2) by ring,rpow_add hpos]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hZ hle (by linarith)) (by positivity)

theorem pairLocal_tail (hδ : 0 < δ) (hx : δ ≤ x.re) (hy : δ ≤ y.re) (hp : p.Prime) :
    ‖(pairLocal x y p)⁻¹ - 1‖ + 1 ≤ exp (5 * (p:ℝ)^(-1-δ)) := by
  let r := (p:ℝ)^(-1-δ)
  have hr : 0 ≤ r := by unfold r; positivity
  have ha (t : ℂ) (ht : δ ≤ t.re) : ‖shiftPower p t / p‖ ≤ r := by
    rw [← shifted_div hp,Complex.norm_natCast_cpow_of_pos hp.pos,Complex.neg_re,Complex.add_re,
      Complex.one_re]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)
  have hb (t : ℂ) (ht : δ ≤ t.re) :
      ‖(1 - shiftPower p t / p)⁻¹ - 1‖ + 1 ≤ exp (2*r) := by
    have hu := shiftPower_bound hp (hδ.le.trans ht)
    have he := eulerDen_ne hp hu
    rw [← one_div,div_sub' he,mul_one,sub_sub_cancel,div_eq_mul_inv,norm_mul]
    apply le_trans _ (Real.add_one_le_exp _)
    rw [mul_comm (2:ℝ)]
    exact add_le_add_left (mul_le_mul (ha t ht) (eulerDen_inv hp hu) (norm_nonneg _) hr) _
  have hc : ‖1 - (shiftPower p x * shiftPower p y) / p - 1‖ + 1 ≤ exp r := by
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,← shiftPower_add hp]
    apply le_trans _ (Real.add_one_le_exp _)
    exact add_le_add_left (ha (x+y) (by rw [Complex.add_re]; linarith)) _
  rw [pairLocal,ζLocal,inv_div,div_eq_mul_inv,mul_inv,
    show 5*(p:ℝ)^(-1-δ) = r+(2*r+2*r) by unfold r; ring,exp_add,exp_add]
  exact (norm_mul_error _ _).trans (mul_le_mul hc ((norm_mul_error _ _).trans
    (mul_le_mul (hb x hx) (hb y hy) (by positivity) (exp_pos _).le)) (by positivity) (exp_pos _).le)


theorem product_exp_bound {s : Finset ℕ} {f : ℕ → ℂ} {g : ℕ → ℝ}
    (hf : ∀ p ∈ s, ‖f p - 1‖+1 ≤ exp (g p)) :
    ‖(∏ p ∈ s, f p)-1‖+1 ≤ exp (∑ p ∈ s, g p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp,sum_insert hp,exp_add]
    exact (norm_mul_error _ _).trans
      (mul_le_mul (hf _ (mem_insert_self _ _)) (ih (fun q hq => hf q (mem_insert_of_mem hq)))
        (by positivity) (exp_pos _).le)

theorem partial_ratio (hδ : 0 < δ) (hx : δ ≤ x.re) (hy : δ ≤ y.re)
    (hZ : 0 < Z) {U : ℝ} (hU : Z ≤ U) :
    ‖pairPartial x y Z / pairPartial x y U - 1‖+1 ≤ exp (5 * (Z^(-δ/2)*(2/δ))) := by
  have hs : smallPrimes Z ⊆ smallPrimes U := fun p hp => mem_smallPrimes.mpr
    ⟨(mem_smallPrimes.mp hp).1,(mem_smallPrimes.mp hp).2.trans hU⟩
  have he : pairPartial x y Z ≠ 0 := prod_ne_zero_iff.mpr fun p hp =>
    pairLocal_ne (hδ.le.trans hx) (hδ.le.trans hy) (mem_smallPrimes.mp hp).1
  have hh : pairPartial x y Z / pairPartial x y U =
      ∏ p ∈ smallPrimes U \ smallPrimes Z, (pairLocal x y p)⁻¹ := by
    have hu : pairPartial x y U =
        (∏ p ∈ smallPrimes U \ smallPrimes Z, pairLocal x y p) * pairPartial x y Z :=
      (prod_sdiff hs).symm
    rw [hu,prod_inv_distrib,div_eq_mul_inv,mul_inv,mul_left_comm,mul_inv_cancel₀ he,mul_one]
  rw [hh]
  apply (product_exp_bound (g := fun p => 5 * (p:ℝ)^(-1-δ)) (fun p hp =>
    pairLocal_tail hδ hx hy (mem_smallPrimes.mp (mem_sdiff.mp hp).1).1)).trans
  rw [← mul_sum]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (euler_sum_tail hδ hZ U) (by norm_num))

theorem truncate_zeta (hδ : 0 < δ) (hx : δ ≤ x.re) (hy : δ ≤ y.re) (hZ : 0 < Z) :
    ‖pairPartial x y Z / pairLimit x y - 1‖+1 ≤ exp (5 * (Z^(-δ/2)*(2/δ))) := by
  have hx' := hδ.trans_le hx
  have hy' := hδ.trans_le hy
  have hh := (tendsto_const_nhds (x := pairPartial x y Z)).div
    (pairPartial_limit hx' hy') (pairLimit_ne hx' hy')
  apply le_of_tendsto (((hh.sub_const 1).norm).add_const 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop Z)] with n hn
  exact partial_ratio hδ hx hy hZ hn

end Progressions.Selberg
