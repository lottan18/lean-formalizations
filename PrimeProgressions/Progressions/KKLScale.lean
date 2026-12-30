import Progressions.RepairedInput
open Filter Real
noncomputable section
namespace Progressions.Reference

theorem interval_room {h : ℕ} (hh : 2 ≤ h) :
    ∀ᶠ N : ℕ in atTop, 3 * stepLimit h N ≤ stepLimit (h^2) N := by
  filter_upwards [log_large 3] with N hn
  have hl : 1 ≤ log N := by linarith
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm]
  exact (mul_le_mul (Nat.floor_le (by positivity : 0 ≤ log N ^ h)) hn.le
    (by norm_num) (by positivity)).trans
    ((pow_succ (log N) h).symm.le.trans
      (pow_le_pow_right₀ hl (by nlinarith : h+1 ≤ h^2)))

theorem room {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (m C h : ℕ) :
    ∀ᶠ X : ℕ in atTop, (stepLimit h (size w X))^(m+1) * stepLimit (h^2) (size w X) *
      (modulus w X)^C ≤ size w X := by
  filter_upwards [modulus_bound hw hw',log_large 1,(size_large hw hw').eventually (log_large 1),
    (size_large hw hw').eventually (eventually_gt_atTop 1),
    log_margin hw hw' zero_lt_one (h*(m+1) + h^2 + 4*C)] with X hW hl hN hn he
  let N := size w X
  have hp : 0 < log N := lt_trans zero_lt_one hN
  have ht (j : ℕ) : (stepLimit j N:ℝ) ≤ log X^j :=
    (Nat.floor_le (pow_nonneg hp.le _)).trans (pow_le_pow_left₀ hp.le
      (log_le_log (by unfold N; positivity) (Nat.cast_le.mpr (Nat.div_le_self _ _))) j)
  rw [rpow_one,pow_add,pow_add,pow_mul,pow_mul] at he
  have hs : margin N ≤ N := Nat.succ_le_of_lt (Nat.sqrt_lt_self hn)
  have hb := (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) (ht h) (m+1))
    (ht (h^2)) (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) hW C)
    (by positivity) (by positivity)).trans (he.le.trans (Nat.cast_le.mpr hs))
  exact_mod_cast hb

end Progressions.Reference
