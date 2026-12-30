import Mathlib.Tactic.LinearCombination
import OddPowers.VMVTMesh

/-! The cost of a single iteration. -/
noncomputable section
open Finset
namespace OddPowers.VMVT


variable {d l b a H : ℕ} {C D : ℝ}

lemma cost_interpolation (hl : 1 ≤ l) (ha : l*a = (d-l+1)*b) (n H : ℕ)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (η δ : ℝ) :
    cost d n (d-l) η δ C H a * cost d n (l-1) η δ D H b ^ (d-l) ≤
      cost d (n+1) l η δ (C*D) H b ^ (d-l+1) := by
  have he := slope_identity hl ha n
  have hx : (η + δ) * H - slope d n (d-l) * η * a +
      ((d-l:ℕ):ℝ) * ((η + δ) * H - slope d n (l-1) * η * b) =
      (((d-l+1:ℕ):ℝ)) * ((η + δ) * H - slope d (n+1) l * η * b) := by
    rw [Nat.cast_add,Nat.cast_one]
    linear_combination -η * he
  have hc : C * D^(d-l) ≤ (C*D)^(d-l+1) := by
    rw [mul_pow]
    exact mul_le_mul
      (by simpa only [pow_one] using pow_le_pow_right₀ hC (Nat.le_add_left 1 (d-l)))
      (pow_le_pow_right₀ hD (Nat.le_succ _))
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  simp only [cost,mul_pow,←Real.exp_nat_mul]
  rw [mul_mul_mul_comm C,← Real.exp_add,hx,←mul_pow C]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

lemma cost_restrict (d n l b : ℕ) (ha : a ≤ H) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (hC : 1 ≤ C) (hD : 1 ≤ D) :
    C * Real.exp (δ/2 * (↑(a-1:ℕ):ℝ)) * cost d n l η (δ/2) D H b ≤
      cost d n l η δ (C*D) H b := by
  unfold cost
  rw [mul_mul_mul_comm C,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by have := one_le_mul_of_one_le_of_one_le hC hD; linarith)
  have he : (↑(a-1:ℕ):ℝ) ≤ H := by exact_mod_cast (by omega : a-1 ≤ H)
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left he hδ.le])

end OddPowers.VMVT
end

