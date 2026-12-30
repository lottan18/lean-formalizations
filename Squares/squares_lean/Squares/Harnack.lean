import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Harnack comparison from Schwarz's lemma
No form of Harnack's inequality is assumed. -/
noncomputable section
open Set Metric Complex
namespace Squares.Harnack

theorem schwarz_closed {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hzero : g 0 = 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖g z‖ ≤ ‖z‖ := by
  by_cases hz0 : z = 0
  · simp [hz0, hzero]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  by_contra h
  have ha : ‖z‖ < ‖g z‖ := lt_of_not_ge h
  let R : ℝ := (‖g z‖ / ‖z‖ + 1) / 2
  have hR : 1 < R := by
    dsimp [R]
    have hdiv : 1 < ‖g z‖ / ‖z‖ := (lt_div_iff₀ hr).mpr (by simpa using ha)
    linarith
  have hm : MapsTo g (ball (0 : ℂ) 1) (ball (g 0) R) := by
    intro w hw
    rw [hzero, mem_ball_zero_iff]
    exact (hbound w hw).trans_lt hR
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hm (mem_ball_zero_iff.mpr hz)
  simp only [hzero, dist_zero_right, div_one] at hs
  have heq : R * ‖z‖ = (‖g z‖ + ‖z‖) / 2 := by
    dsimp [R]
    field_simp [hr.ne']
    ring
  rw [heq] at hs
  linarith

lemma cayley_denom_ne_zero {w : ℂ} {b : ℝ} (hw : 0 ≤ w.re) (hb : 0 < b) :
    w + (b : ℂ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [add_re, ofReal_re, zero_re] at hr
  linarith

lemma cayley_norm_le_one {w : ℂ} {b : ℝ} (hw : 0 ≤ w.re) (hb : 0 < b) :
    ‖(w - (b : ℂ)) / (w + (b : ℂ))‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr (cayley_denom_ne_zero hw hb))]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, ofReal_re,
    sub_im, ofReal_im, sub_zero, add_re, add_im, add_zero]
  nlinarith

lemma real_lower_of_cayley {w : ℂ} {b r : ℝ}
    (hw : 0 ≤ w.re) (hb : 0 < b) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hn : ‖(w - (b : ℂ)) / (w + (b : ℂ))‖ ≤ r) :
    (1 - r) * b ≤ (1 + r) * w.re := by
  have hd : 0 < ‖w + (b : ℂ)‖ := norm_pos_iff.mpr (cayley_denom_ne_zero hw hb)
  rw [norm_div, div_le_iff₀ hd] at hn
  have hsq := (sq_le_sq₀ (norm_nonneg (w - (b : ℂ)))
    (mul_nonneg hr0 hd.le)).mpr hn
  simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply, sub_re, ofReal_re,
    sub_im, ofReal_im, sub_zero, add_re, add_im, add_zero] at hsq
  have hi : 0 ≤ (1 - r ^ 2) * w.im ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  have hleft : 0 ≤ r * (w.re + b) := mul_nonneg hr0 (by linarith)
  have hsum : 0 < w.re + b := by linarith
  nlinarith [sq_nonneg (w.re - b - r * (w.re + b))]

def diskToHalfPlane (x : ℝ) (z : ℂ) : ℂ := (x : ℂ) * (1 + z) / (1 - z)

lemma disk_denom_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : (1 : ℂ) - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  simp [this] at hz

lemma diskToHalfPlane_re_pos {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (diskToHalfPlane x z).re := by
  have hn : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr (disk_denom_ne_zero hz)
  have hnorm : z.re ^ 2 + z.im ^ 2 < 1 := by
    have hh := (sq_lt_sq₀ (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 1)).mpr hz
    rw [Complex.sq_norm] at hh
    simpa only [Complex.normSq_apply, one_pow, pow_two, one_mul] using hh
  unfold diskToHalfPlane
  rw [Complex.div_re, ← add_div]
  apply div_pos _ hn
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
    zero_add, one_re, one_im, add_re, add_im, sub_re, sub_im]
  nlinarith [mul_pos hx (sub_pos.mpr hnorm)]

lemma diskToHalfPlane_differentiable (x : ℝ) :
    DifferentiableOn ℂ (diskToHalfPlane x) (ball 0 1) := by
  apply DifferentiableOn.div
  · exact (differentiableOn_const (x : ℂ)).mul ((differentiableOn_const (1 : ℂ)).add differentiableOn_id)
  · exact (differentiableOn_const (1 : ℂ)).sub differentiableOn_id
  · intro z hz
    exact disk_denom_ne_zero (mem_ball_zero_iff.mp hz)

@[simp] lemma diskToHalfPlane_zero (x : ℝ) : diskToHalfPlane x 0 = x := by
  simp [diskToHalfPlane]

/-- Harnack's inequality on the unit disk for real parts of holomorphic functions. -/
theorem disk_harnack {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hnonneg : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (f z).re)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - ‖z‖) * (f 0).re ≤ (1 + ‖z‖) * (f z).re := by
  have hzero : 0 ≤ (f 0).re := hnonneg 0 (by simp)
  have hw : 0 ≤ (f z).re := hnonneg z (mem_ball_zero_iff.mpr hz)
  rcases eq_or_lt_of_le hzero with heq | hb
  · rw [← heq, mul_zero]
    positivity
  let F : ℂ → ℂ := fun w => f w - ((f 0).im : ℂ) * I
  have hre (w : ℂ) : (F w).re = (f w).re := by simp [F]
  have hFzero : F 0 = ((f 0).re : ℂ) := by
    apply Complex.ext <;> simp [F]
  let g : ℂ → ℂ := fun w => (F w - ((f 0).re : ℂ)) / (F w + ((f 0).re : ℂ))
  have hF : DifferentiableOn ℂ F (ball 0 1) :=
    hf.sub (differentiableOn_const _)
  have hg : DifferentiableOn ℂ g (ball 0 1) := by
    apply (hF.sub (differentiableOn_const _)).div (hF.add (differentiableOn_const _))
    intro w hw
    exact cayley_denom_ne_zero (by rw [hre]; exact hnonneg w hw) hb
  have hgzero : g 0 = 0 := by simp [g, hFzero]
  have hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ 1 := by
    intro w hw
    exact cayley_norm_le_one (by rw [hre]; exact hnonneg w hw) hb
  have hn := schwarz_closed hg hgzero hbound hz
  have hout := real_lower_of_cayley (w := F z) (by rw [hre]; exact hw)
    hb (norm_nonneg z) hz hn
  simpa only [hre] using hout

/-- The right half-plane. -/
def rightHalfPlane : Set ℂ := {z | 0 < z.re}

/-- The exact half-plane comparison used by the paper. -/
theorem halfPlane_harnack {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f rightHalfPlane)
    (hnonneg : ∀ z ∈ rightHalfPlane, 0 ≤ (f z).re)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (x / y) * (f (x : ℂ)).re ≤ (f (y : ℂ)).re := by
  have hy : 0 < y := hx.trans_le hxy
  have hsum : 0 < y + x := add_pos hy hx
  let r : ℝ := (y - x) / (y + x)
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hxy) hsum.le
  have hr1 : r < 1 := (div_lt_one hsum).mpr (by linarith)
  have hrnorm : ‖(r : ℂ)‖ = r := by simp [abs_of_nonneg hr0]
  have hmap : MapsTo (diskToHalfPlane x) (ball (0 : ℂ) 1) rightHalfPlane := by
    intro w hw
    exact diskToHalfPlane_re_pos hx (mem_ball_zero_iff.mp hw)
  have hcomp : DifferentiableOn ℂ (fun w => f (diskToHalfPlane x w)) (ball 0 1) :=
    hf.comp (diskToHalfPlane_differentiable x) hmap
  have hval : diskToHalfPlane x (r : ℂ) = (y : ℂ) := by
    unfold diskToHalfPlane r
    push_cast
    have hc : (y : ℂ) + (x : ℂ) ≠ 0 := by exact_mod_cast hsum.ne'
    have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp [hc, hxC]
    ring
  have hd := disk_harnack hcomp
    (fun w hw => hnonneg _ (hmap hw)) (z := (r : ℂ)) (by rw [hrnorm]; exact hr1)
  rw [diskToHalfPlane_zero, hval, hrnorm] at hd
  have hcoeff : (1 - r) * (y + x) = 2 * x ∧
      (1 + r) * (y + x) = 2 * y := by
    dsimp [r]
    constructor <;> field_simp <;> ring
  have hh := mul_le_mul_of_nonneg_right hd hsum.le
  rw [mul_right_comm (1 - r), mul_right_comm (1 + r), hcoeff.1, hcoeff.2] at hh
  have hmul : x * (f (x : ℂ)).re ≤ y * (f (y : ℂ)).re := by linarith
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hy).mpr
  simpa only [mul_comm] using hmul

/-- The open sector used in the lower-bound argument. -/
def sector (κ : ℝ) : Set ℂ := {z | z ≠ 0 ∧ |z.arg| < Real.pi / (2 * κ)}

/-- Principal fractional power taking the right half-plane into the sector. -/
def sectorRoot (κ : ℝ) (z : ℂ) : ℂ := z ^ ((1 / κ : ℝ) : ℂ)

lemma sectorRoot_mapsTo {κ : ℝ} (hκ : 1 ≤ κ) :
    MapsTo (sectorRoot κ) rightHalfPlane (sector κ) := by
  intro z hz
  have hk : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hzRe : 0 < z.re := hz
  have hz0 : z ≠ 0 := by intro heq; simp [heq] at hzRe
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hzRe)
  have hquot : |z.arg / κ| < Real.pi / (2 * κ) := by
    rw [abs_div, abs_of_pos hk]
    rw [← div_div]
    exact (div_lt_div_iff_of_pos_right hk).mpr harg
  have hpi : Real.pi / (2 * κ) ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    nlinarith
  have habs : |z.arg / κ| < Real.pi := hquot.trans_le (hpi.trans (by nlinarith [Real.pi_pos]))
  have him : (Complex.log z * ((1 / κ : ℝ) : ℂ)).im = z.arg / κ := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, Complex.log_im, div_eq_mul_inv, one_mul]
  have hlog := Complex.log_exp (x := Complex.log z * ((1 / κ : ℝ) : ℂ))
    (by rw [him]; exact (abs_lt.mp habs).1)
    (by rw [him]; exact (abs_lt.mp habs).2.le)
  constructor
  · unfold sectorRoot
    rw [Complex.cpow_def_of_ne_zero hz0]
    exact Complex.exp_ne_zero _
  · change |(sectorRoot κ z).arg| < _
    have heq : (sectorRoot κ z).arg = z.arg / κ := by
      rw [← Complex.log_im, sectorRoot, Complex.cpow_def_of_ne_zero hz0, hlog, him]
    rw [heq]
    exact hquot

lemma sectorRoot_differentiable (κ : ℝ) :
    DifferentiableOn ℂ (sectorRoot κ) rightHalfPlane := by
  apply differentiableOn_id.cpow_const
  intro z hz
  exact Complex.mem_slitPlane_iff.mpr (.inl hz)

lemma sectorRoot_real_rpow {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    sectorRoot κ ((x ^ κ : ℝ) : ℂ) = (x : ℂ) := by
  unfold sectorRoot
  rw [← Complex.ofReal_cpow (Real.rpow_nonneg hx.le κ), ← Real.rpow_mul hx.le]
  simp [hκ.ne']

/-- Sector Harnack, deduced from Schwarz and principal-power transport. -/
theorem sector_harnack {κ : ℝ} (hκ : 1 ≤ κ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (sector κ))
    (hnonneg : ∀ z ∈ sector κ, 0 ≤ (f z).re)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (x / y) ^ κ * (f (x : ℂ)).re ≤ (f (y : ℂ)).re := by
  have hk : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hy : 0 < y := hx.trans_le hxy
  have hmap := sectorRoot_mapsTo hκ
  have hd : DifferentiableOn ℂ (fun z => f (sectorRoot κ z)) rightHalfPlane :=
    hf.comp (sectorRoot_differentiable κ) hmap
  have hn : ∀ z ∈ rightHalfPlane, 0 ≤ (f (sectorRoot κ z)).re :=
    fun z hz => hnonneg _ (hmap hz)
  have hh := halfPlane_harnack hd hn (x := x ^ κ) (y := y ^ κ)
    (Real.rpow_pos_of_pos hx κ) (Real.rpow_le_rpow hx.le hxy hk.le)
  rw [sectorRoot_real_rpow hk hx, sectorRoot_real_rpow hk hy] at hh
  rwa [Real.div_rpow hx.le hy.le] 

end Squares.Harnack
