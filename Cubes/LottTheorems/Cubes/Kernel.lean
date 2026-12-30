import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic

/-!
# The Archimedean factor on the major arcs

In Lemma 4.2 of Fan–Lott–Magyar–Matolcsi–Ruzsa, arXiv:2611.05267v2,
the cosine transform of the triangular weight is a squared sinc.
-/

namespace LottTheorems.Cubes

/-- The real Archimedean factor `J(t)` of Lemma 4.2. -/
noncomputable def majorArcKernel (t : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (2 * (Real.pi * t) * u)

private theorem triangularIntegral (k : ℝ) (hk : k ≠ 0) :
    (∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (k * u)) = (1 - Real.cos k) / k ^ 2 := by
  let F : ℝ → ℝ := fun u ↦ (1 - u) * Real.sin (k * u) / k - Real.cos (k * u) / k ^ 2
  have der (u : ℝ) : HasDerivAt F ((1 - u) * Real.cos (k * u)) u := by
    have hku : HasDerivAt (fun v : ℝ ↦ k * v) k u := by
      simpa using (hasDerivAt_id u).const_mul k
    have hlin : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := by
      exact (hasDerivAt_id u).const_sub (1 : ℝ)
    convert ((hlin.mul hku.sin).div_const k).sub (hku.cos.div_const (k ^ 2)) using 1 <;>
      first | rfl | (field_simp [hk]; ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (a := 0) (b := 1) (fun u _ ↦ der u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h]
  simp [F]
  ring

/-- Lemma 4.2, the evaluation of `J(t)`. Mathlib's sinc includes the removable
value at zero. -/
theorem majorArcKernel_eq_sinc_sq (t : ℝ) :
    majorArcKernel t = Real.sinc (Real.pi * t) ^ 2 := by
  by_cases ht : t = 0
  · subst t
    simp only [majorArcKernel, mul_zero, zero_mul, Real.cos_zero, mul_one, Real.sinc_zero, one_pow]
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun u : ℝ ↦ u)
      (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..),
      intervalIntegral.integral_const, integral_id]
    norm_num
  · let x := Real.pi * t
    have hx : x ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
    have hk : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
    change 2 * (∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (2 * x * u)) = Real.sinc x ^ 2
    rw [triangularIntegral _ hk, Real.cos_two_mul_eq_one_sub, Real.sinc_of_ne_zero hx]
    field_simp
    ring

@[simp] theorem majorArcKernel_zero : majorArcKernel 0 = 1 := by
  simp [majorArcKernel_eq_sinc_sq]

/-- The Archimedean factor lies in the unit interval at every frequency. -/
theorem majorArcKernel_bounds (t : ℝ) : 0 ≤ majorArcKernel t ∧ majorArcKernel t ≤ 1 := by
  rw [majorArcKernel_eq_sinc_sq]
  exact ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).2 (Real.abs_sinc_le_one _)⟩

/-- The cubic change of variables at the end of the proof of Lemma 4.2,
with the continuous weight `h_X(u) = 6u²/X³ (1-u³/X³)`. -/
theorem weighted_cubic_integral_eq_kernel {X : ℝ} (hX : 0 < X) (β : ℝ) :
    (∫ u in (0 : ℝ)..X,
      (6 * u ^ 2 / X ^ 3 * (1 - u ^ 3 / X ^ 3)) * Real.cos (2 * Real.pi * β * u ^ 3)) =
      majorArcKernel (β * X ^ 3) := by
  let f (u : ℝ) := u ^ 3 / X ^ 3
  let g (v : ℝ) := 2 * ((1 - v) * Real.cos (2 * (Real.pi * (β * X ^ 3)) * v))
  have hder (u : ℝ) : HasDerivAt f (3 * u ^ 2 / X ^ 3) u := by
    simpa [f] using ((hasDerivAt_id u).pow 3).div_const (X ^ 3)
  have sub := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := X) (f := f) (f' := fun u ↦ 3 * u ^ 2 / X ^ 3) (g := g)
    (fun u _ ↦ hder u) (by fun_prop) (by dsimp [g]; fun_prop)
  have phase (u : ℝ) : 2 * (Real.pi * (β * X ^ 3)) * (u ^ 3 / X ^ 3) = 2 * Real.pi * β * u ^ 3 := by
    field_simp [ne_of_gt hX]
  calc
    _ = ∫ u in (0 : ℝ)..X, (g ∘ f) u * (3 * u ^ 2 / X ^ 3) := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only [Function.comp_apply, f, g, phase]
      ring
    _ = ∫ v in (0 : ℝ)..1, g v := by simpa [f, ne_of_gt hX] using sub
    _ = _ := intervalIntegral.integral_const_mul _ _

end LottTheorems.Cubes
