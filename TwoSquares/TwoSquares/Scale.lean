import TwoSquares.Construction

/-!
# From the smooth Fourier bound to the two main statements
We spend part of ε on the scale H = N^(1/4 - δ), so that the Gaussian
tail is exponentially small in a positive power of N. This avoids logs.
-/
noncomputable section
namespace TwoSquares
open Real Filter

/-- The scale estimate needed from the circle method. This allows the
product window sampled from the paper's U, and needs only its real part. -/
def SmoothBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∃ D : Window H,
    ∀ θ : ℝ, -(C * H ^ (-(1/2 : ℝ) + δ)) ≤ D.transform θ

theorem tail_eventually {a : ℝ} (ha : a < 1/4) :
    ∀ᶠ N : ℕ in atTop, tailFactor ((N : ℝ) ^ a) N ≤ (N : ℝ)⁻¹ := by
  let b := 1 - a * 4
  have hb : 0 < b := by dsimp [b]; linarith
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have he := (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1/16)
    (-1 / b)).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [ht.eventually he, eventually_ge_atTop 1] with N hN hn
  have hp : (0 : ℝ) < N := by exact_mod_cast hn
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul,
    abs_of_pos (inv_pos.mpr hp), ← Real.rpow_mul hp.le,
    show b * (-1 / b) = -1 by field_simp, Real.rpow_neg_one] at hN
  apply le_trans _ hN
  apply Real.exp_le_exp.mpr
  have hb' : (N : ℝ) ^ b = N / ((N : ℝ) ^ a)^4 := by
    rw [show b = 1 - a * 4 from rfl, Real.rpow_sub hp, Real.rpow_one,
      Real.rpow_mul hp.le]
    norm_num
  rw [hb']
  exact le_of_eq (by ring)

theorem scale_loss {N : ℕ} (hn : 1 ≤ N) {a : ℝ} (ha : a < 1/4)
    (ht : tailFactor ((N : ℝ) ^ a) N ≤ (N : ℝ)⁻¹) :
    loss ((N : ℝ) ^ a) N / Z ((N : ℝ) ^ a) ≤ (7 / κ) * (N : ℝ) ^ (-a) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0 : ℝ) < N := by linarith
  have hH := Real.rpow_pos_of_pos hp a
  have hsq : ((N : ℝ) ^ a)^2 ≤ N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num; linarith : a * (↑(2 : ℕ) : ℝ) ≤ 1)).trans
      (Real.rpow_one _).le
  have hL : loss ((N : ℝ) ^ a) N ≤ 7 := by
    unfold loss
    calc
      _ ≤ 1 + 2 * (N : ℝ)⁻¹ * (1 + 2 * (N : ℝ)) := by
        have ht0 : 0 < tailFactor ((N : ℝ) ^ a) N := Real.exp_pos _
        gcongr
      _ ≤ 7 := by field_simp; linarith
  calc
    _ ≤ 7 / (κ * (N : ℝ) ^ a) :=
      div_le_div₀ (by norm_num) hL (mul_pos κ_pos hH) (Z_lower hH)
    _ = _ := by rw [Real.rpow_neg hp.le]; ring

theorem large_witness (h : SmoothBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      ∃ c, Witness N (B * (N : ℝ) ^ (-(1/8 : ℝ) + ε)) c := by
  let δ : ℝ := min ε (1/16)
  have hd : 0 < δ := lt_min hε (by norm_num)
  have hdε : δ ≤ ε := min_le_left _ _
  have hd1 : δ ≤ 1/16 := min_le_right _ _
  let a : ℝ := 1/4 - δ
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : a < 1/4 := by dsimp [a]; linarith
  obtain ⟨C, hc, hmain⟩ := h δ hd
  have hk := κ_pos
  refine ⟨C + 7 / κ, by positivity, ?_⟩
  have hs : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, tail_eventually ha', hs.eventually hmain] with N hn ht hw
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0 : ℝ) < N := by linarith
  obtain ⟨D, hD⟩ := hw
  refine ⟨_, (D.finite_witness (Real.rpow_pos_of_pos hp _) hn hD).mono ?_⟩
  rw [add_mul, ← Real.rpow_mul hp.le]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hc.le)
    ((scale_loss hn ha' ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · apply Real.rpow_le_rpow_of_exponent_le h1
    dsimp [a]
    nlinarith [sq_nonneg δ]
  · apply Real.rpow_le_rpow_of_exponent_le h1
    dsimp [a]
    linarith

/-- Theorem 1.1 assuming the smooth Fourier estimate. -/
theorem powerSaving_of_smoothBound (h : SmoothBound) : PowerSaving := by
  intro ε hε
  obtain ⟨B, hb, hw⟩ := large_witness h hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp hw
  let C : ℝ := max B M
  have hc : 0 < C := lt_of_lt_of_le hb (le_max_left _ _)
  refine ⟨C, hc, ?_⟩
  intro N hn
  by_cases hm : M ≤ N
  · obtain ⟨c, hW⟩ := hM N hm
    exact ⟨c, hW.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · refine ⟨_, (trivial_witness hn).mono ?_⟩
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
    have hp : (0 : ℝ) < N := by linarith
    have he : (N : ℝ) ≤ C :=
      le_trans (by exact_mod_cast (lt_of_not_ge hm).le : (N : ℝ) ≤ M) (le_max_right _ _)
    calc
      (1 : ℝ) = N * (N : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hp.ne']
      _ ≤ _ := mul_le_mul he (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (by positivity) hc.le

theorem sarkozy_of_smoothBound (h : SmoothBound) : Sarkozy :=
  sarkozy_of_powerSaving (powerSaving_of_smoothBound h)

end TwoSquares
