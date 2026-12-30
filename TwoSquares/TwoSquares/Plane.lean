import TwoSquares.CellLine
import Mathlib.MeasureTheory.Integral.Prod

/-! Poisson summation in each compact coordinate after the zero Gaussian
mode. Grouping by the first nonzero frequency avoids a conditional exchange. -/
noncomputable section
namespace TwoSquares.Paper
open Real MeasureTheory Finset

def point (u : Profile) (t x y : ℝ) := u.integrand t (x,y)
def plane (u : Profile) (t : ℝ) := ∫ p, u.integrand t p

theorem point_symm (u : Profile) (t x y : ℝ) : point u t x y = point u t y x := by
  simp only [point, Profile.integrand,base, mul_comm (u.U x), add_comm (x^2)]

theorem point_coord (u : Profile) (t x y : ℝ) :
    point u t x y = (u.U y:ℂ) * coord u t y x := by
  simp only [point, Profile.integrand, coord, slice, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

theorem point_integrable (u : Profile) (t y : ℝ) : Integrable (fun x => point u t x y) := by
  simp_rw [point_coord]
  exact (coord_integrable u t y).const_mul _

theorem line_at {u : Profile} {n : ℕ} {L : ℝ} (hb : LineBound u n L)
    {H : ℝ} (hH : 0 < H) {q s : ℕ} (hs : s < q) (t y : ℝ) :
    ‖((q/H:ℝ):ℂ) * (∑ v ∈ cell H q s, point u t (v/H) y) -
        ∫ x, point u t x y‖ ≤ u.U y * (L * step q H t ^ n) := by
  simp_rw [point_coord]
  rw [← mul_sum, integral_const_mul, mul_left_comm, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (u.nonneg _)]
  exact mul_le_mul_of_nonneg_left (hb hH hs t y) (u.nonneg _)

def cellSum (u : Profile) (H t : ℝ) (q s r : ℕ) :=
  ∑ j ∈ cell H q r, ∑ i ∈ cell H q s, point u t (i/H) (j/H)

theorem plane_estimate {u : Profile} {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (hb : LineBound u n L)
    {H : ℝ} (hH : 0 < H) {q s r : ℕ} (hs : s < q) (hr : r < q) (hsm : (q:ℝ) ≤ H)
    (t : ℝ) :
    ‖((q/H:ℝ):ℂ)^2 * cellSum u H t q s r - plane u t‖ ≤
      (2 * mass u + L) * (L * step q H t ^ n) := by
  let d := (q:ℝ) / H
  let E := L * step q H t ^ n
  have hd : 0 ≤ d := by unfold d; positivity
  have he : 0 ≤ E := mul_nonneg hL (pow_nonneg (step_nonneg hH q t) _)
  let S := cell H q r
  let g (x : ℝ) := (d:ℂ) * ∑ j ∈ S, point u t x (j/H)
  let f (x : ℝ) := ∫ y, point u t x y
  have hg : Integrable g := (integrable_finsetSum S fun j _ =>
    point_integrable u t (j/H)).const_mul _
  have hf : Integrable f := (u.integrand_integrable t).integral_prod_left
  have hu : Integrable u.U := u.cont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (K:=Set.Icc 1 2) isCompact_Icc fun x hx => not_not.mp (mt (u.support x) hx))
  have h1 : ‖(d:ℂ)^2 * cellSum u H t q s r - ∫ x, g x‖ ≤ (mass u + L)*E := by
    unfold g cellSum
    rw [integral_const_mul,integral_finsetSum S (fun j _ => point_integrable u t (j/H)),
      sq,mul_assoc,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd,
      mul_sum,← sum_sub_distrib]
    apply le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (sum_le_sum (s:=S) fun j _ => line_at hb hH hs t (j/H))) hd)
    rw [← sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cell_mass hL hb hH hr hsm) he
  have h2 : ‖(∫ x, g x) - plane u t‖ ≤ mass u * E := by
    have h0 : plane u t = ∫ x, f x := integral_prod _ (u.integrand_integrable t)
    rw [h0, ← integral_sub hg hf, mass, ← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hg.sub hf).norm (hu.mul_const E) fun x => ?_)
    simp only [g, f]
    simp_rw [point_symm u t x]
    exact line_at hb hH hr t x
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∫ x, g x) _).trans
  exact (add_le_add h1 h2).trans_eq (by unfold E; ring)

end TwoSquares.Paper
