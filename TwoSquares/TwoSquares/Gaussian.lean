import TwoSquares.Statements

/-!
# Symmetric discrete Gaussian and its tail
We combine the two signs of v, keeping weight 1/2 at zero. Only the
one-sided lower bound on total mass is necessary for the truncation.
-/
noncomputable section
namespace TwoSquares
open Finset Real

def gauss (H : ℝ) (v : ℕ) : ℝ :=
  if v = 0 then 1/2 else exp (-((v : ℝ)^2 / H^2))

def Z (H : ℝ) : ℝ := ∑' v : ℕ, gauss H v

def ratio (H : ℝ) : ℝ := exp (-(1 / (2 * H^2)))

def κ : ℝ := exp (-1) / 2

theorem κ_pos : 0 < κ := by unfold κ; positivity

theorem gauss_pos (H : ℝ) (v : ℕ) : 0 < gauss H v := by
  unfold gauss
  split <;> positivity

theorem ratio_bounds {H : ℝ} (h : 0 < H) : 0 ≤ ratio H ∧ ratio H < 1 := by
  unfold ratio
  exact ⟨(exp_pos _).le, exp_lt_one_iff.mpr (by simp only [neg_lt_zero]; positivity)⟩

theorem ratio_pow (H : ℝ) (v : ℕ) :
    ratio H ^ v = exp (-((v : ℝ) / (2 * H^2))) := by
  rw [ratio, ← exp_nat_mul]
  congr 1
  ring

theorem gauss_majorant {H : ℝ} (h : 0 < H) (v : ℕ) :
    gauss H v ≤ exp (-((v : ℝ)^2 / (2 * H^2))) * ratio H ^ v := by
  rw [ratio_pow, ← exp_add]
  unfold gauss
  split
  · subst v
    norm_num
  · apply exp_le_exp.mpr
    have hv : (1 : ℝ) ≤ (v : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (by assumption : v ≠ 0)
    field_simp
    linarith

theorem gauss_summable {H : ℝ} (h : 0 < H) : Summable (gauss H) := by
  obtain ⟨h₀, h₁⟩ := ratio_bounds h
  refine Summable.of_nonneg_of_le (fun v ↦ (gauss_pos H v).le) ?_
    (summable_geometric_of_lt_one h₀ h₁)
  intro v
  apply (gauss_majorant h v).trans
  exact mul_le_of_le_one_left (pow_nonneg h₀ v) (exp_le_one_iff.mpr (by
    simp only [neg_nonpos]
    positivity))

theorem Z_lower {H : ℝ} (h : 0 < H) : κ * H ≤ Z H := by
  have step (v : ℕ) (hv : v ∈ range (⌊H⌋₊ + 1)) : κ ≤ gauss H v := by
    have hv' : (v : ℝ) ≤ H :=
      le_trans (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hv)) (Nat.floor_le h.le)
    unfold gauss κ
    split
    · gcongr
      exact exp_le_one_iff.mpr (by norm_num)
    · have hsq : (v : ℝ)^2 / H^2 ≤ 1 := by
        rw [div_le_iff₀ (by positivity), one_mul]
        gcongr
      exact (half_le_self (exp_pos (-1)).le).trans (exp_le_exp.mpr (by linarith))
  calc
    κ * H ≤ κ * ((⌊H⌋₊ : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le κ_pos.le
    _ = ∑ _v ∈ range (⌊H⌋₊ + 1), κ := by simp [mul_comm]
    _ ≤ _ := sum_le_sum step
    _ ≤ Z H := (gauss_summable h).sum_le_tsum _ fun v _ ↦ (gauss_pos H v).le

theorem Z_pos {H : ℝ} (h : 0 < H) : 0 < Z H :=
  (mul_pos κ_pos h).trans_le (Z_lower h)

theorem ratio_sum_le {H : ℝ} (h : 0 < H) :
    ∑' v : ℕ, ratio H ^ v ≤ 1 + 2 * H^2 := by
  obtain ⟨h₀, h₁⟩ := ratio_bounds h
  rw [tsum_geometric_of_lt_one h₀ h₁, inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ratio H)]
  rw [ratio, exp_neg]
  have he := Real.add_one_le_exp (1 / (2 * H^2))
  have hmul := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 2 * H^2)
  have hw : 1 + 2 * H^2 ≤ 2 * H^2 * exp (1 / (2 * H^2)) := by
    calc
      _ = 2 * H^2 * (1 / (2 * H^2) + 1) := by field_simp
      _ ≤ _ := hmul
  have he' := exp_pos (1 / (2 * H^2))
  field_simp
  linarith

def tailFactor (H : ℝ) (N : ℕ) : ℝ := exp (-((N : ℝ) / (16 * H^4)))

/-- Pointwise Gaussian tail in Section 3. -/
theorem gauss_tail {H : ℝ} (h : 0 < H) {v m N : ℕ} (hm : (m : ℝ) ≤ 8 * H^2)
    (hout : N < v^2 * m) : gauss H v ≤ tailFactor H N * ratio H ^ v := by
  apply (gauss_majorant h v).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (ratio_bounds h).1 v)
  apply exp_le_exp.mpr
  have hh : (N : ℝ) ≤ (v : ℝ)^2 * (8 * H^2) := by
    exact le_trans (by exact_mod_cast hout.le) (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  apply neg_le_neg
  field_simp
  linarith

end TwoSquares
