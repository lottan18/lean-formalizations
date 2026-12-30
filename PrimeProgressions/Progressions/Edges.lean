import Progressions.Scales
import Mathlib.Analysis.Real.Sqrt
open Filter Real
noncomputable section
namespace Progressions

theorem margin_upper {X N : ℕ} (hx : 1 < X) (hn : N ≤ X) :
    (margin N:ℝ) ≤ 2 * √(X:ℝ) := by
  have h1 : (1:ℝ) ≤ √(X:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hx.le)
  have hs : (N.sqrt:ℝ) ≤ √(X:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.sqrt_le' N).trans hn
  rw [margin,Nat.cast_add,Nat.cast_one]
  linarith

theorem edge_upper {X N W : ℕ} (d : ℕ) (hx : 1 < X) (hn : N ≤ X) (hp : 0 < W)
    (hw : (W:ℝ) ≤ log X ^ 4) :
    (edgeCost d X W (margin N):ℝ) ≤
      ((d:ℝ)*5*2^(d-1)) * log X ^ 4 * √(X:ℝ) * (X:ℝ)^(d-1) := by
  have h1 : (1:ℝ) ≤ √(X:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hx.le)
  have hb := margin_upper hx hn
  have ht : (1:ℝ) ≤ (W:ℝ) * √(X:ℝ) := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hp) h1
  have h2 : 2 * ((W:ℝ) * (margin N:ℝ)) + 1 ≤ 5 * log X ^ 4 * √(X:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) W),
      mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg (X:ℝ))]
  have h3 : (X:ℝ)+1 ≤ 2*X := by linarith [show (1:ℝ) < X by exact_mod_cast hx]
  unfold edgeCost
  push_cast
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) d))
    (pow_le_pow_left₀ (by positivity) h3 (d-1)) (by positivity) (by positivity)).trans_eq
  rw [mul_pow]
  ring

theorem edge_small {a δ : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ) (d k : ℕ) :
    ∀ᶠ X : ℕ in atTop, (edgeCost d X (modulus a X) (margin (size a X)):ℝ) ≤
      δ/2 * volume d k X := by
  by_cases hd : d = 0
  · subst d
    filter_upwards [log_large 1] with X hx
    simp only [edgeCost,zero_mul,Nat.cast_zero,volume]
    have : 0 < log X := by linarith
    positivity
  let D := (d:ℝ)*5*2^(d-1)
  have hD : 0 < D := by unfold D; positivity
  filter_upwards [modulus_bound ha ha',eventually_gt_atTop 1,
    log_small (4+k) (by norm_num : (0:ℝ)<1/2) (by positivity : 0 < δ/2/D)]
    with X hw hx he
  have hl := log_pos (by exact_mod_cast hx : (1:ℝ) < X)
  apply (edge_upper d hx (Nat.div_le_self _ _) (primorial_pos _) hw).trans
  rw [volume,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [← Real.sqrt_eq_rpow,div_mul_eq_mul_div,le_div_iff₀ hD] at he
  calc
    _ = (log X ^ (4+k) * D) * √(X:ℝ) * (X:ℝ)^(d-1) := by rw [pow_add]; unfold D; ring
    _ ≤ (δ/2 * √(X:ℝ)) * √(X:ℝ) * (X:ℝ)^(d-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_assoc (δ/2), Real.mul_self_sqrt (by positivity),mul_assoc,
        ← pow_succ',Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd)]

end Progressions
