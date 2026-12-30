import OddPowers.ArcScale
import OddPowers.WeylLimit

/-! Major and minor estimates together. The lower bound has the scale
M^(s(1-σ+2δ)) uniformly in the Fourier variable. -/
noncomputable section
open Real
namespace OddPowers

variable {k M s : ℕ} {σ δ : ℝ}

private lemma rational_approx (α Y : ℝ) (hY : 1 ≤ Y) :
    ∃ r : ℚ, (r.den:ℝ) ≤ Y ∧ IsCoprime r.num (r.den:ℤ) ∧
      |α-r.num/r.den| ≤ 1/(Y*r.den) ∧ |α-r.num/r.den| ≤ 1/(r.den:ℝ)^2 := by
  obtain ⟨r,hr,hq⟩ := exists_rat_abs_sub_le_and_den_le α
    (show 0 < ⌊Y⌋₊ from Nat.le_floor (by simpa using hY))
  have hr₀ := r.den_pos
  have hr₁ : 0 < (r.den:ℝ) := by exact_mod_cast hr₀
  have hy := zero_lt_one.trans_le hY
  have hq' : (r.den:ℝ) ≤ Y := (Nat.cast_le.mpr hq).trans (Nat.floor_le hy.le)
  rw [Rat.cast_def] at hr
  have hα : |α-r.num/r.den| ≤ 1/(Y*r.den) := hr.trans (one_div_le_one_div_of_le
    (by positivity) (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one Y).le hr₁.le))
  refine ⟨r,hq',Int.isCoprime_iff_nat_coprime.mpr ?_,hα,
    hα.trans (one_div_le_one_div_of_le (by positivity) (by rw [sq]; gcongr))⟩
  simpa only [Int.natAbs_natCast] using r.reduced

private lemma arc_dichotomy (hk : 2 ≤ k) (ho : Odd k) (he : Even s) (hs : s < k)
    (hσ : Admissible k σ) (hd : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℕ, 1 ≤ M → Tail k M ((M:ℝ)^(δ-k)) →
      ∀ α : ℝ, ∃ y : ℂ,
        ‖weighted k M ((M:ℝ)^(δ-k)) α - y‖ ≤ A * (M:ℝ)^(1-σ+2*δ) ∧
        margin k s * ‖y‖^s ≤ (y^s).re := by
  obtain ⟨C,hC,hW⟩ := hσ.2 δ hd
  let A := max (23*(1+C*3^σ)) (C*(2*cutoff k+1)^σ)
  have hk0 : 0 < k := by omega
  have hσ0 := hσ.1
  have hσ' := hσ.limit hk
  have hσ1 : σ ≤ 1 := le_trans (le_mul_of_one_le_left hσ0.le
    (show 1 ≤ (k:ℝ) by exact_mod_cast hk0)) hσ'
  have hD := cutoff_ge hk0
  refine ⟨A,by unfold A; positivity,?_⟩
  intro M hM ht α
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hM0 := zero_lt_one.trans_le hM1
  have hρ : 0 < (M:ℝ)^(δ-k) := by positivity
  obtain ⟨r,hq,ha,hβ,hβ'⟩ := rational_approx α (cutoff k * (M:ℝ)^(k-1))
    (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hM1))
  have hq0 : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  rcases le_total ((r.den:ℝ)*cutoff k) ((M:ℝ)^(1-δ)) with h|h
  · have : NeZero r.den := ⟨r.den_pos.ne'⟩
    obtain ⟨hqM,hstep⟩ := major_scale hk0 hM1 hq0 hd h hβ
    have hb := hW.rational hk hσ0 hσ' hd hC r.den_pos ha
    have hb1 : 1 ≤ 1+C*(3^σ*(r.den:ℝ)^(1-σ+δ)) := le_add_of_nonneg_right (by positivity)
    have hu := major_approx hk0 hρ hM ht (by exact_mod_cast hqM) hstep hb1 hb
    refine ⟨_,hu.trans ?_,major_sector ho he hs r.num (by rwa [parameter_re])⟩
    have hx : 0 ≤ 1-σ+δ := by linarith
    have hl : (r.den:ℝ)^(1-σ+δ) ≤ (M:ℝ)^(1-σ+2*δ) :=
      (rpow_le_rpow hq0.le hqM hx).trans (rpow_le_rpow_of_exponent_le hM1 (by linarith))
    have h1 : 1 ≤ (M:ℝ)^(1-σ+2*δ) := one_le_rpow hM1 (by linarith)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ C*3^σ)]
  · refine ⟨0,?_,?_⟩
    · rw [sub_zero]
      apply (hW.smooth hk0 hσ0 hσ' hd hC hM r.den_pos ha hβ' hρ).trans
      apply (mul_le_mul_of_nonneg_left
        (minor_scale hk0 hσ0 hσ1 hM1 hq0 hd h hq) hC.le).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · by_cases hs0 : s = 0
      · simp [hs0,margin]
      simp [hs0]

theorem weighted_lower (hk : 2 ≤ k) (ho : Odd k) (he : Even s) (hs : s < k)
    (hσ : Admissible k σ) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → Tail k M ((M:ℝ)^(δ-k)) →
      ∀ α : ℝ, -(C * ((M:ℝ)^(1-σ+2*δ))^s) ≤ (weighted k M ((M:ℝ)^(δ-k)) α ^ s).re := by
  obtain ⟨A,hA,ha⟩ := arc_dichotomy hk ho he hs hσ hd
  obtain ⟨B,hB,hb⟩ := sector_bound (margin_pos hs) s
  refine ⟨B*A^s,by positivity,?_⟩
  intro M hM ht α
  obtain ⟨y,hy,hy'⟩ := ha M hM ht α
  rw [mul_assoc,← mul_pow]
  exact hb _ _ _ hy hy'

end OddPowers
