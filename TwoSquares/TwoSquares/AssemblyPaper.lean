import TwoSquares.Spatial
import TwoSquares.Weight

/-! Reassemble the three coordinates of equation (17) before normalizing. -/
noncomputable section
namespace TwoSquares.Paper
open Real Finset Local MajorArc Profile Poisson.Gaussian

theorem total_upper {u : Profile} {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (hb : LineBound u n L)
    {H : ℝ} (hh : 1 ≤ H) : u.total H ≤ (mass u + L)*H := by
  have hH : 0 < H := by linarith
  have h := cell_mass hL hb hH (show 0 < (1:ℕ) by omega) (by simpa using hh)
  simpa [cell, Nat.mod_one,total, sample, div_le_iff₀ hH, ← div_eq_inv_mul] using h

theorem point_main {u : Profile} {H : ℝ} (hh : 0 < H) (β : ℝ) (p : ℕ × ℕ) :
    ((u.sample H p.1 * u.sample H p.2 : ℝ):ℂ) * oscillatoryIntegral H (β*normForm p) =
    ((√π * H : ℝ):ℂ) * point u (β*H^4) (p.1/H) (p.2/H) := by
  have he : denominator H (β*normForm p) = base (β*H^4) (p.1/H,p.2/H) := by
    have h0 := Complex.ofReal_ne_zero.mpr hh.ne'
    simp only [denominator,base,normForm]
    push_cast
    field_simp
  rw [integral_formula_root hh,he,point,Profile.integrand,
    show (-1/2:ℂ) = -(1/2:ℂ) by ring, Complex.cpow_neg, div_eq_mul_inv]
  unfold sample
  ring

def gaussCost (u : Profile) (L : ℝ) (n : ℕ) :=
  (mass u + L)^2 * √π * dilationCost n / 2

theorem dilation_sum {u : Profile} {n : ℕ} (hn : 0 < n)
    {L : ℝ} (hL : 0 ≤ L) (hb : LineBound u (2*n) L)
    {H : ℝ} (hh : 1 ≤ H) (ht : 0 < u.total H) (θ : ℝ) (r : ℚ) :
    ‖paperB u.U H θ - ((√π * H / 2:ℝ):ℂ) * mix u r H ((θ-r)*H^4)‖ ≤
      gaussCost u L n * H^3 * step r.den H ((θ-r)*H^4)^(2*n) := by
  have hH : 0 < H := by linarith
  let t := (θ-(r:ℝ))*H^4
  let E := √π * H * dilationCost n * step r.den H t^(2*n)
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg (by positivity) (dilationCost_nonneg _))
    (pow_nonneg (step_nonneg hH _ _) _)
  let w := fun p : ℕ × ℕ => u.sample H p.1 * u.sample H p.2
  have hw (p) : 0 ≤ w p := mul_nonneg (u.nonneg _) (u.nonneg _)
  let S := grid H ×ˢ grid H
  have hsum : ∑ p ∈ S, w p = u.total H ^ 2 := by
    simp only [S,w,total,sum_product,sq,sum_mul_sum]
  have hterm (p : ℕ × ℕ) (hp : p ∈ S) :
      ‖((1/2:ℝ):ℂ) * ((w p:ℂ) * ∑' k : ℤ, kernel H (θ*normForm p) k) -
        ((√π * H / 2:ℝ):ℂ) * (A r p * point u t (p.1/H) (p.2/H))‖ ≤
        w p * E / 2 := by
    have hpoint := point_main (u:=u) hH (θ-r) p
    have he := dilation hH θ r p ((u.window H hH ht).upper p hp) hn
    let z := oscillatoryIntegral H ((θ-r)*normForm p)
    have hr : ((√π * H / 2:ℝ):ℂ) * (A r p * point u t (p.1/H) (p.2/H)) =
        ((1/2:ℝ):ℂ) * ((w p:ℂ) * (A r p * z)) := by
      unfold t w z
      rw [show ((√π * H / 2:ℝ):ℂ) = ((1/2:ℝ):ℂ) * ((√π * H:ℝ):ℂ) by push_cast; ring]
      linear_combination - ((1/2:ℝ):ℂ) * A r p * hpoint
    rw [hr, ← mul_sub, ← mul_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hw p), abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (hw p))
      (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by unfold E t; ring)
  rw [u.paperB_sampling hH, mix, mul_sum, mul_sum, ← sum_sub_distrib]
  apply ((norm_sum_le _ _).trans (sum_le_sum hterm)).trans
  rw [← sum_div,← sum_mul,hsum]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ht.le (total_upper hL hb hh) 2) hE) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by unfold E t gaussCost; ring)

def leading (u : Profile) (H t : ℝ) (r : ℚ) :=
  ((√π * H^3 / 2:ℝ):ℂ) * C r.den (numerator r) * plane u t

open Filter
open scoped ContDiff

theorem unnormalized_poisson {u : Profile} (hu : ContDiff ℝ ∞ u.U)
    {n : ℕ} (hn : 0 < n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ H : ℝ in atTop, ∀ θ : ℝ, ∀ r : ℚ, (r.den:ℝ) ≤ H →
      ‖paperB u.U H θ - leading u H ((θ-r)*H^4) r‖ ≤
        D * H^3 * step r.den H ((θ-r)*H^4)^(2*n) := by
  obtain ⟨L,hL,hb⟩ := line_bound hu (show 1 < 2*n by omega)
  have hC : 0 ≤ gaussCost u L n := by
    have := dilationCost_nonneg n
    unfold gaussCost
    positivity
  have hP : 0 ≤ planeCost u L := by
    have := mass_nonneg u
    unfold planeCost
    positivity
  let D := gaussCost u L n + √π / 2 * planeCost u L
  refine ⟨D+1, by unfold D; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), u.total_eventually_pos] with H hh ht
  intro θ r hr
  let t := (θ-(r:ℝ))*H^4
  let a := ((√π*H/2:ℝ):ℂ)
  have hH : 0 < H := by linarith
  have he : leading u H t r = a * ((H:ℂ)^2 * C r.den (numerator r) * plane u t) := by
    unfold leading a
    push_cast
    ring
  have ha : ‖a‖ = √π*H/2 := by
    unfold a
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (a * mix u r H t) _).trans
  rw [he, ← mul_sub a, norm_mul, ha]
  apply (add_le_add (dilation_sum hn hL hb hh ht θ r)
    (mul_le_mul_of_nonneg_left (mix_error hL hb hH hr t) (by positivity : 0 ≤ √π*H/2))).trans
  calc
    _ = D * H^3 * step r.den H t^(2*n) := by unfold D t; ring
    _ ≤ _ := by
      have := step_nonneg hH r.den t
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith : D ≤ D+1) (by positivity)) (pow_nonneg this _)

end TwoSquares.Paper
