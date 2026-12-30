import GroupIntersective.LevelParameters

/-! Absorption of the derivative, comparison and Hölder factors. -/
noncomputable section
open Real
namespace GroupIntersective.GS

variable {α N : ℝ} {s d m : ℕ}

private theorem budget_growth (ha : 0 < α) (h : loss α ≤ (d:ℝ)*m) (s : ℕ) :
    2^s * (2:ℝ) ≤ budget α s * 3^(d*m) := by
  have hu : 1/α ≤ (3:ℝ)^(d*m) := by
    calc
      _ = exp (loss α) := (exp_log (by positivity)).symm
      _ ≤ exp (((d*m:ℕ):ℝ)*1) := exp_le_exp.mpr (by push_cast; linarith)
      _ ≤ _ := by rw [exp_nat_mul]; gcongr; linarith [exp_one_lt_d9]
  rw [div_le_iff₀ ha] at hu
  calc
    _ ≤ (3:ℝ)^s * 2 * (3^(d*m)*α) := mul_le_mul
      (by gcongr; norm_num) hu (by positivity) (by positivity) |>.trans' (le_of_eq (mul_one _).symm)
    _ = _ := by rw [budget]; ring

private theorem cost_power (ha : 0 < α) (hd : 1 ≤ d)
    (hi : loss α ≤ (d:ℝ)*m) (hu : (d:ℝ)*m ≤ (129/128)*loss α)
    (hm : 1 ≤ m) (s : ℕ) :
    budget α s^(2*m-1) * (2^s*2) * (2^d * ((16*(m:ℝ))^m)^d) ≤ ceiling α s d ^ m := by
  have hb := budget_pos ha s
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hz : (96:ℝ)*m ≤ 2048*loss α / d := (le_div_iff₀ hd').mpr
    (by nlinarith [show 0 ≤ (d:ℝ)*m by positivity])
  calc
    _ ≤ budget α s^(2*m-1) * (budget α s * 3^(d*m)) *
      (2^(d*m) * ((16*(m:ℝ))^m)^d) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (budget_growth ha hi s) (by positivity))
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
            (Nat.le_mul_of_pos_right _ hm)) (by positivity)) (by positivity) (by positivity)
    _ = (budget α s^2 * ((96:ℝ)*m)^d)^m := by
      rw [←mul_assoc (budget α s^(2*m-1)),pow_sub_one_mul (by omega : 2*m ≠ 0)]
      simp only [mul_pow,←pow_mul]
      rw [Nat.mul_comm m d,show (96:ℝ) = 3*(2*16) by norm_num,mul_pow,mul_pow]
      ring
    _ ≤ _ := by
      unfold ceiling
      gcongr

theorem close_level (ha : 0 < α) (hd : 1 ≤ d) (hle : (d:ℝ) ≤ loss α/128)
    (hi : loss α ≤ (d:ℝ)*m) (hu : (d:ℝ)*m ≤ (129/128)*loss α)
    (hm : 1 ≤ m) (hN : ceiling α s d < N)
    (h : N^(2*m) ≤ budget α s^(2*m-1) * (2^s *
      (2^d * ((16*(m:ℝ))^m)^d * N^m + budget α s^(2*m)))) : False := by
  have hb := budget_pos ha s
  have hpos := (sq_pos_of_pos hb).trans_le ((ceiling_lower s hd hle).trans hN.le)
  have hc : 1 ≤ 2^d * ((16*(m:ℝ))^m)^d :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (one_le_pow₀ (by have : (1:ℝ) ≤ m := (by exact_mod_cast hm); linarith)))
  have he : budget α s^(2*m) ≤ 2^d * ((16*(m:ℝ))^m)^d * N^m := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) ((ceiling_lower s hd hle).trans hN.le) _).trans
      (le_mul_of_one_le_left (by positivity) hc)
  have hx : 0 < ceiling α s d := (sq_pos_of_pos hb).trans_le (ceiling_lower s hd hle)
  apply (not_lt_of_ge h)
  calc
    _ ≤ budget α s^(2*m-1) * (2^s *
        (2^d * ((16*(m:ℝ))^m)^d * N^m + 2^d * ((16*(m:ℝ))^m)^d * N^m)) := by gcongr
    _ = (budget α s^(2*m-1) * (2^s*2) * (2^d * ((16*(m:ℝ))^m)^d)) * N^m := by ring
    _ ≤ ceiling α s d ^ m * N^m := mul_le_mul_of_nonneg_right
      (cost_power ha hd hi hu hm s) (by positivity)
    _ < N^m * N^m := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hN hx.le (by omega)) (by positivity)
    _ = _ := by rw [←pow_add,two_mul]

end GroupIntersective.GS
