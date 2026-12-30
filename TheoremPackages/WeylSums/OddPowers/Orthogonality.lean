import OddPowers.Weight

/-! # Orthogonality, Parseval and the final integral comparison -/
noncomputable section
open MeasureTheory Real Finset
namespace OddPowers
variable {N k s : ℕ} {A : Finset ℕ} {w : ℕ → ℝ}

theorem frequency_zero (hw : Summable w) {m : ℤ}
    (h : ∀ n, w n ≠ 0 → m+n ≠ 0 ∧ m-n ≠ 0) :
    (∫ t in (0:ℝ)..1, wave m t * transform w t) = 0 := by
  let F (n : ℕ) (t : ℝ) := wave m t * (2*w n*wave n t)
  have hf (n) : Continuous (F n) := by unfold F; fun_prop
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have hi (n) : Integrable (F n) μ :=
    (hf n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs : Summable (fun n => ∫ t, ‖F n t‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      _ (hw.abs.mul_left 2)
    intro n
    have hb (t) : ‖F n t‖ ≤ 2 * |w n| := by
      unfold F
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)).trans (transform_bound w n t)
    refine (integral_mono (hi n).norm (integrable_const _) hb).trans_eq ?_
    simp [μ]
  have hz (n) : (∫ t, F n t ∂μ) = 0 := by
    change (∫ t in Set.Ioc (0:ℝ) 1, F n t) = 0
    rw [← intervalIntegral.integral_of_le zero_le_one]
    by_cases hn : w n = 0
    · simp [F,hn]
    have he : F n = fun t => (2*w n)*(wave m t * wave n t) := funext fun _ => by
      unfold F; ring
    rw [he,intervalIntegral.integral_const_mul,wave_ortho (h n hn).1 (h n hn).2,mul_zero]
  have he (t) : wave m t * transform w t = ∑' n, F n t := by
    rw [transform,← tsum_mul_left]
  simp_rw [he]
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_tsum_of_summable_integral_norm hi hs]
  simp [hz]

/-- Equation (1.4), also valid for the finite weight in §4. -/
theorem orthogonality (ha : Avoids k s A) (hw : Summable w) (hs : Supported k s w) :
    (∫ t in (0:ℝ)..1, energy A t * transform w t) = 0 := by
  have hc := transform_cont hw
  simp only [energy,sum_mul]
  rw [intervalIntegral.integral_finsetSum (by intros; apply Continuous.intervalIntegrable; fun_prop)]
  apply sum_eq_zero
  intro x hx
  rw [intervalIntegral.integral_finsetSum (by intros; apply Continuous.intervalIntegrable; fun_prop)]
  apply sum_eq_zero
  intro y hy
  apply frequency_zero hw
  intro n hn
  obtain ⟨a,ha',he⟩ := hs n hn
  have h₁ := ha x hx y hy a ha'
  have h₂ := ha y hy x hx a ha'
  omega

/-- Add the uniform error E to the transform. Integrating the resulting
nonnegative function against the energy charges exactly E·|A| by (3.4). -/
theorem compare_integral (hA : A ⊆ Icc 1 N) (ha : Avoids k s A)
    (hw : Summable w) (hs : Supported k s w)
    {E L t : ℝ} (hE : 0 ≤ E) (hL : 0 < L) (ht : 0 < t)
    (ht' : t ≤ 1) (ht'' : N*π*2*t ≤ 1)
    (hglobal : ∀ α : ℝ, -E ≤ transform w α)
    (hnear : ∀ α ∈ Set.Icc 0 t, L ≤ transform w α) :
    (A.card:ℝ)*L*t ≤ 2*E := by
  let F (x : ℝ) := energy A x * transform w x + E * energy A x
  have hc := transform_cont hw
  have hF : Continuous F := by unfold F; fun_prop
  have he : (∫ x in (0:ℝ)..1, F x) = E*A.card := by
    unfold F
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),orthogonality ha hw hs,
      intervalIntegral.integral_const_mul,energy_int,zero_add]
  have hf (x) : 0 ≤ F x := by
    unfold F
    nlinarith [mul_nonneg (energy_nonneg A x) (neg_le_iff_add_nonneg'.mp (hglobal x))]
  have hmin (x) (hx : x ∈ Set.Icc 0 t) : (A.card:ℝ)^2/2*L ≤ F x := by
    have hl := (mul_le_mul (energy_near hA hx.1
      ((mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans ht'')) (hnear x hx)
      hL.le (energy_nonneg A x))
    exact hl.trans (le_add_of_nonneg_right (mul_nonneg hE (energy_nonneg A x)))
  have h₀ := intervalIntegral.integral_mono_on (μ:=volume) ht.le intervalIntegrable_const
    (hF.intervalIntegrable 0 t) hmin
  have h₁ := intervalIntegral.integral_mono_interval (μ:=volume) (f:=F) le_rfl ht.le ht'
    (Filter.Eventually.of_forall hf) (hF.intervalIntegrable 0 1)
  have h := h₀.trans (h₁.trans_eq he)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  by_cases hz : A.card = 0
  · simp [hz,hE]
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (A.card:ℝ))).mp
  linarith

end OddPowers
