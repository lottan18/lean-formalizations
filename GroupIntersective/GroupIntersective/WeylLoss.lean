import GroupIntersective.WeylNumbers
import GroupIntersective.Fourier
import GroupIntersective.Size

/-! Equations (8.1), (8.4), (8.8). The scales here retain their
exact powers, before any subpolynomial factors are suppressed. -/
noncomputable section
open Real Polynomial Finset
namespace GroupIntersective

def sieveCutoff (X : ℝ) := exp ((log X)^((1:ℝ)/2))
def weylCutoff (ε X : ℝ) := exp ((log X)^(modulusExponent ε))
def logWeight (k : ℕ) (X : ℝ) := (log X)^(exp 1 * k)
def weylT (k : ℕ) (X b N : ℝ) :=
  logWeight k X * (b * log (b*N^(k+1))^(k^2))^(((2:ℝ)^k)⁻¹)

theorem cutoff_ratio {X : ℝ} (hX : 1 ≤ log X) {ε : ℝ} (he : 0 < ε) :
    -log (weylCutoff ε X) / log (sieveCutoff X) = -F ε X := by
  have h0 : 0 < log X := by linarith
  rw [weylCutoff,sieveCutoff,log_exp,log_exp,modulusExponent_eq he,Real.rpow_add h0,
    neg_div,mul_div_cancel_left₀ _ (by positivity)]
  rfl

theorem cutoff_bounds {X : ℝ} (hX : 1 ≤ log X) (k : ℕ) :
    2 ≤ sieveCutoff X ∧ (log (sieveCutoff X))^(exp 1 * k) ≤ logWeight k X := by
  have h0 : 0 < log X := by linarith
  rw [sieveCutoff,log_exp,logWeight]
  refine ⟨exp_one_gt_two.le.trans (exp_le_exp.mpr (one_le_rpow hX (by norm_num))),?_⟩
  exact Real.rpow_le_rpow (by positivity)
    (rpow_le_self_of_one_le hX (by norm_num)) (by positivity)

theorem weylT_ge {k : ℕ} (hk : 2 ≤ k) {X b N : ℝ} (hX : 1 ≤ log X) (hb : 1 ≤ b)
    (hN : 2 ≤ N) : 1 ≤ weylT k X b N := by
  have hh : (3:ℝ) ≤ b*N^(k+1) := by
    have ht : (2:ℝ)^2 ≤ N^(k+1) :=
      (pow_le_pow_left₀ (by norm_num) hN 2).trans (pow_le_pow_right₀ (by linarith) (by omega))
    nlinarith
  have hl : 1 ≤ log (b*N^(k+1)) :=
    Sieve.log_three_gt.le.trans (log_le_log (by norm_num) hh)
  exact one_le_mul_of_one_le_of_one_le (one_le_rpow hX (by positivity))
    (one_le_rpow (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hl)) (by positivity))

theorem weylSum_le (f : ℤ[X]) {N : ℝ} (hN : 0 ≤ N) (U θ : ℝ) :
    ‖weylSum f U N θ‖ ≤ N := by
  classical
  unfold weylSum
  apply (norm_sum_le _ _).trans
  simp only [e_norm,sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (box_card_le hN)

theorem equation_8_8 {k q : ℕ} {b N X Z ε : ℝ} (hq : 0 < q) (hle : (q:ℝ) ≤ N^k)
    (hb : 1 ≤ b) (hN : 2 ≤ N) (hX : 1 ≤ log X) (hZ : 0 < Z)
    (hcut : -log Z / log (sieveCutoff X) = -F ε X) :
    let r := ((2:ℝ)^k)⁻¹
    weylLoss k b q N (sieveCutoff X) Z ≤
      N * (logWeight k X * exp (-F ε X) +
        weylT k X b N * (((q:ℝ)⁻¹)^r + (Z/N)^r + (q * Z^k/N^k)^r)) := by
  intro r
  have hb0 : 0 < b := by linarith
  have hN0 : 0 < N := by linarith
  have hX0 : 0 < log X := by linarith
  have hu : 1 ≤ b*q*N := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hb (by exact_mod_cast hq)) (by linarith)
  have hu' : b*q*N ≤ b*N^(k+1) := by
    rw [pow_succ,← mul_assoc]
    gcongr
  have hlog := log_nonneg hu
  have hlog' := log_nonneg (hu.trans hu')
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hadd : (((q:ℝ)⁻¹ + Z/N) + q*Z^k/(b*N^k))^r ≤
      ((q:ℝ)⁻¹)^r + (Z/N)^r + (q*Z^k/N^k)^r := by
    apply (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hr.le hr').trans
    exact add_le_add (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hr.le hr')
      (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (le_mul_of_one_le_left (by positivity) hb)) hr.le)
  rw [weylLoss,hcut,mul_assoc N]
  apply mul_le_mul_of_nonneg_left _ hN0.le
  apply le_trans (mul_le_mul_of_nonneg_right (cutoff_bounds hX k).2 (by positivity))
  rw [mul_add,weylT,mul_assoc (logWeight k X)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by unfold logWeight; positivity)
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog (log_le_log (by positivity) hu') _) hb0.le)
    hr.le) hadd (by positivity) (by positivity)

end GroupIntersective
