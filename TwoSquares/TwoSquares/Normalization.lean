import TwoSquares.AssemblyPaper

/-! The normalization constant, Appendix B and the norm bound in (14). -/
noncomputable section
namespace TwoSquares.Paper
open Real Finset Local MeasureTheory Filter
open scoped ContDiff

def CU (u : Profile) := √π / 2 * mass u ^ 2

theorem mass_pos (u : Profile) : 0 < mass u := by
  obtain ⟨x,hx⟩ := u.positive
  exact u.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero u.compactSupport u.nonneg hx.ne'

theorem CU_pos (u : Profile) : 0 < CU u := by
  have := mass_pos u
  unfold CU
  positivity

theorem integral_mass (u : Profile) :
    (∫ p : ℝ × ℝ, u.U p.1 * u.U p.2) = mass u ^ 2 := by
  rw [mass,sq]
  exact integral_prod_mul u.U u.U

theorem plane_zero (u : Profile) : plane u 0 = ((mass u ^ 2 : ℝ):ℂ) := by
  rw [← integral_mass, ← integral_complex_ofReal]
  simp [plane,Profile.integrand,base]

theorem W_norm (u : Profile) (t : ℝ) : ‖u.W t‖ ≤ 1 := by
  have hm := mass_pos u
  have hi := u.cont.integrable_of_hasCompactSupport (μ:=volume) u.compactSupport
  change ‖plane u t / ((mass u ^ 2:ℝ):ℂ)‖ ≤ 1
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    div_le_one (by positivity),← integral_mass]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono (u.integrand_integrable t).norm (hi.mul_prod hi) fun p => ?_
  change ‖point u t p.1 p.2‖ ≤ _
  rw [point_coord,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (u.nonneg _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (u.nonneg _)
  apply (slice_bound (fun x => (u.U x:ℂ)) (by norm_num : (-1/2:ℝ) ≤ 0) t p.2 p.1).trans
  simp [abs_of_nonneg (u.nonneg _)]

theorem leading_eq (u : Profile) (H t : ℝ) (r : ℚ) :
    leading u H t r = C r.den (numerator r) * u.W t * ((CU u*H^3:ℝ):ℂ) := by
  have hm := Complex.ofReal_ne_zero.mpr (mass_pos u).ne'
  change _ = C r.den (numerator r) * (plane u t / ((mass u ^ 2:ℝ):ℂ)) * _
  unfold leading CU
  push_cast
  field_simp

theorem leading_zero (u : Profile) (H : ℝ) :
    leading u H 0 0 = ((CU u * H^3:ℝ):ℂ) := by
  simp [leading,plane_zero,CU,C]
  ring

theorem lemma_3_1 {u : Profile} (hu : ContDiff ℝ ∞ u.U) (A : ℝ) (hA : 0 < A) :
    0 < CU u ∧ ∃ D : ℝ, 0 < D ∧ ∀ᶠ H : ℝ in atTop,
      ‖paperB u.U H 0 - ((CU u * H^3:ℝ):ℂ)‖ ≤ D * H^(-A) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (A+3)
  have hn' : (0:ℝ) < n := by linarith
  obtain ⟨D,hD,h⟩ := unnormalized_poisson hu (show 0 < n by exact_mod_cast hn')
  refine ⟨CU_pos u,D,hD,?_⟩
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with H he hh
  have hp : 0 < H := by linarith
  have hz := he 0 0 (by simpa)
  simp only [Rat.cast_zero,sub_zero,zero_mul,leading_zero,step,Rat.den_zero,Nat.cast_one,
    one_div,abs_zero,add_zero,mul_one] at hz
  refine hz.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD.le
  rw [inv_pow,← Real.rpow_natCast H 3,← Real.rpow_natCast H (2*n),← div_eq_mul_inv,← Real.rpow_sub hp]
  apply Real.rpow_le_rpow_of_exponent_le hh
  push_cast
  linarith

theorem B_lower {u : Profile} (hu : ContDiff ℝ ∞ u.U) :
    ∀ᶠ H : ℝ in atTop, CU u / 2 * H^3 ≤ u.B H 0 := by
  obtain ⟨hc,D,hD,he⟩ := lemma_3_1 hu 1 (by norm_num)
  filter_upwards [he,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (D/(CU u/2))]
    with H h hh hi
  have hp : 0 < H := by linarith
  rw [u.paperB_zero hp,← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,Real.rpow_neg_one] at h
  have h1 := (div_le_iff₀ (half_pos hc)).mp hi
  have h2 : D * H⁻¹ ≤ H^3 * (CU u/2) :=
    (mul_le_of_le_one_right hD.le (inv_le_one_of_one_le₀ hh)).trans
      (h1.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hh (by norm_num)) (half_pos hc).le))
  linarith [(abs_le.mp h).1]

end TwoSquares.Paper
