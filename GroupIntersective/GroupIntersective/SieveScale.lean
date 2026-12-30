import GroupIntersective.Remainder
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Choice of the sieve level and the error terms in (A.4). -/
noncomputable section
open Real
open scoped Nat
namespace GroupIntersective.Sieve

def sieveC := 4 / log (log 3)
def sieveError (U H : ℝ) := H * exp (-(1/4) * log H / log U)
def level (H : ℝ) := exp (log H / 2)
def depth (U H : ℝ) := log (level H) / log (2*U)
def errorConstant (k : ℕ) := (2*mertensConstant)^k * (k !:ℝ)

theorem log_three_gt : 1 < log 3 := (lt_log_iff_exp_lt (by norm_num)).mpr exp_one_lt_three
theorem sieveC_pos : 0 < sieveC := div_pos (by norm_num) (log_pos log_three_gt)
theorem errorConstant_pos (k : ℕ) : 0 < errorConstant k := by
  have := mertensConstant_pos
  unfold errorConstant
  positivity

variable {H U : ℝ}

theorem level_square (hH : 0 < H) : level H ^ 2 = H := by
  rw [level,← Real.exp_nat_mul,Nat.cast_two,show 2 * (log H/2) = log H by ring,exp_log hH]

theorem large_log (hU : 3 ≤ U) (h : sieveC * log U * log (log U) ≤ log H) :
    4 * log U ≤ log H := by
  have h1 := log_le_log (by norm_num) hU
  have h2 := log_le_log (zero_lt_one.trans log_three_gt) h1
  have hp := log_pos log_three_gt
  apply le_trans _ h
  rw [sieveC,div_mul_eq_mul_div]
  have hl : 0 < log U := by linarith [log_three_gt]
  apply le_trans _ (mul_le_mul_of_nonneg_left h2
    (by positivity :
      0 ≤ 4 * log U / log (log 3)))
  rw [div_mul_cancel₀ _ hp.ne']

theorem level_ge (hU : 3 ≤ U) (h : sieveC * log U * log (log U) ≤ log H) :
    2 ≤ level H := by
  have h1 := log_le_log (by norm_num) hU
  rw [level,← log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)]
  linarith [log_three_gt,large_log hU h,log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ 3 by norm_num)]

theorem depth_ge (hU : 3 ≤ U) (h : sieveC * log U * log (log U) ≤ log H) :
    1 ≤ depth U H := by
  have h1 := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ U by linarith)
  have h2 := log_pos (show 1 < 2*U by linarith)
  rw [depth,level,log_exp,le_div_iff₀ h2,Real.log_mul (by norm_num) (by linarith)]
  linarith [large_log hU h]

theorem level_root (hU : 3 ≤ U) (h : sieveC * log U * log (log U) ≤ log H) :
    2 * U = (level H)^(1 / depth U H) := by
  have hpos := log_pos (show 1 < 2*U by linarith)
  have hd := log_pos (show 1 < level H by linarith [level_ge hU h])
  rw [Real.rpow_def_of_pos (show 0 < level H by linarith [level_ge hU h]),depth,
    show log (level H) * (1 / (log (level H) / log (2*U))) = log (2*U) by field_simp,
    exp_log (by linarith)]

theorem depth_error (hU : 3 ≤ U) (h : sieveC * log U * log (log U) ≤ log H) :
    exp (-depth U H) ≤ exp (-(1/4) * log H / log U) := by
  have h1 := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ U by linarith)
  have h2 := log_pos (show 1 < 2*U by linarith)
  have h3 := log_pos (show 1 < U by linarith)
  have h4 : 0 ≤ log H := by linarith [large_log hU h]
  rw [Real.exp_le_exp,depth,level,log_exp,← neg_div,div_le_div_iff₀ h2 h3,
    log_mul (by norm_num) (by linarith)]
  nlinarith

theorem equation_A_4 (hH : 0 < H) (hU : 3 ≤ U)
    (h : sieveC * log U * log (log U) ≤ log H) (k : ℕ) :
    level H * (mertensConstant * log (level H))^k ≤ errorConstant k * sieveError U H := by
  have h1 := log_le_log (by norm_num) hU
  have h2 := log_three_gt
  have h3 : 0 ≤ log H := by linarith [large_log hU h]
  have h4 := pow_div_factorial_le_exp (log H/4) (show 0 ≤ log H / 4 by positivity) k
  rw [div_le_iff₀ (by positivity : (0:ℝ)<(k !:ℝ))] at h4
  have h5 : exp (log H/2 + log H/4) ≤ sieveError U H := by
    conv_rhs => rw [sieveError,← exp_log hH,log_exp,← Real.exp_add]
    rw [Real.exp_le_exp,← sub_le_iff_le_add',le_div_iff₀ (by linarith : 0 < log U)]
    nlinarith
  unfold level
  rw [log_exp,show mertensConstant * (log H/2) = (2*mertensConstant)*(log H/4) by ring,
    mul_pow]
  calc
    _ ≤ exp (log H/2) * ((2*mertensConstant)^k * (exp (log H/4) * (k !:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4
        (pow_nonneg (mul_nonneg (by norm_num) mertensConstant_pos.le) _)) (exp_pos _).le
    _ = errorConstant k * exp (log H/2 + log H/4) := by
      rw [errorConstant,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (errorConstant_pos k).le

end GroupIntersective.Sieve
