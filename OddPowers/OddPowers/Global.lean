import OddPowers.Scale

/-! # Dirichlet approximation and a simultaneous lower bound at all frequencies -/
noncomputable section
open Real
namespace OddPowers
variable {k s N : ℕ} {w : ℕ → ℕ → ℝ} {F : ℝ → ℝ} {τ δ : ℝ}

theorem global_lower (hk : 1 < k) (ho : Odd k) (he : Even s)
    (hF : ∀ x, 0 ≤ F x) (ha : Major k s w F) (hb : Minor k w τ)
    (ht : 0 ≤ τ) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ α : ℝ,
      -(C * (N:ℝ)^(1-save k τ+δ)) ≤ transform (w N) α := by
  obtain ⟨A,hA,h₁⟩ := ha δ hd
  obtain ⟨B,hB,h₂⟩ := hb δ hd
  let C := max (A*(2:ℝ)^((1:ℝ)/2)) (B*3^τ)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro N hN α
  let u := (k:ℝ)⁻¹
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk.le)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  let Y := (N:ℝ)^(1-u)
  have hY : 1 ≤ Y := one_le_rpow hn (sub_nonneg.mpr hu')
  obtain ⟨r,hr,hq⟩ := exists_rat_abs_sub_le_and_den_le α
    (show 0 < ⌊Y⌋₊ from Nat.le_floor (by simpa using hY))
  have hr₀ := r.den_pos
  have hr₁ : 0 < (r.den:ℝ) := by exact_mod_cast hr₀
  have hy := zero_lt_one.trans_le hY
  have hq' : (r.den:ℝ) ≤ Y := (Nat.cast_le.mpr hq).trans (Nat.floor_le hy.le)
  have hα : |α-r| ≤ 1/(Y*r.den) := hr.trans (one_div_le_one_div_of_le
    (by positivity) (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one Y).le hr₁.le))
  rcases le_total (r.den:ℝ) ((N:ℝ)^u) with h|h
  · let : NeZero r.den := ⟨hr₀.ne'⟩
    have hα' := hα
    rw [Rat.cast_def] at hα'
    have hm := (h₁ N r.den hN r.num α).trans
      (major_power (τ:=τ) hn hr₁ hA.le hu.le hu' hd.le h hα')
    have hz := mul_nonneg (mul_nonneg (main_nonneg (q:=r.den) ho he r.num)
      (Nat.cast_nonneg N)) (hF (N*(α-r.num/r.den)))
    have hl : A*2^((1:ℝ)/2) ≤ C := le_max_left _ _
    have hh := mul_le_mul_of_nonneg_right hl
      (by positivity : 0 ≤ (N:ℝ)^(1-u*min τ (1/2)+δ))
    change -(C * (N:ℝ)^(1-u*min τ (1/2)+δ)) ≤ _
    linarith [(abs_le.mp hm).1]
  · have heq : |α-r| ≤ 1/(r.den:ℝ)^2 := hα.trans
      (one_div_le_one_div_of_le (by positivity) (by rw [sq]; gcongr))
    have hm := (h₂ N hN α r heq).trans (minor_power hn hr₁ hB.le hu.le ht h hq')
    exact (abs_le.mp (hm.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))).1

end OddPowers
