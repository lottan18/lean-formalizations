import Progressions.Diagonal
open Real Filter Finset
noncomputable section
namespace Progressions.Diagnostic

theorem sharper_W {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᶠ X : ℕ in atTop, (modulus a X : ℝ) ≤ log (log X) ^ 4 := by
  have hh : ∀ᶠ X : ℕ in atTop, 1 < log (log X) :=
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_gt_atTop 1)
  filter_upwards [hh] with X hx
  have h := log_pos hx
  have he : (level a X:ℝ) ≤ log (log (log X)) :=
    (Nat.floor_le (mul_pos ha h).le).trans (mul_le_of_le_one_left h.le ha')
  have hg : 0 < log (log X) := by linarith
  apply (Nat.cast_le.mpr (primorial_le_four_pow (level a X))).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← log_le_log_iff (by positivity) (by positivity),
    log_pow,log_pow]
  norm_num
  exact (mul_le_mul he (log_le_self (by norm_num : (0:ℝ) ≤ 4)) (log_pos (by norm_num)).le
    h.le).trans_eq (mul_comm _ _)

theorem height {a η : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (he : 0 < η) :
    ∀ᶠ X : ℕ in atTop, log X ≤ (amplitude (modulus a X) (size a X) η 1)^2 := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ) (by norm_num : (0:ℝ)<1/2)).def
    (by positivity : 0 < η/20)
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hh, sharper_W ha ha',log_large 1,size_sq ha ha',
    eventually_gt_atTop 1] with X h hw hl hs hx
  have hl' := zero_lt_one.trans hl
  have hu : (modulus a X:ℝ) ≤ η / 20 * √(log X) := by
    apply hw.trans
    rw [sqrt_eq_rpow]
    simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg
      (log_pos hl).le 4),abs_of_nonneg (rpow_nonneg hl'.le _)] using h
  have hw' : (0:ℝ) < modulus a X := Nat.cast_pos.mpr (primorial_pos _)
  have hφ : (1:ℝ) ≤ (modulus a X).totient :=
    Nat.one_le_cast.mpr (Nat.totient_pos.mpr (primorial_pos _))
  have hsize := size_log hx hs
  have hz : 0 ≤ log (size a X) := by linarith
  have heb : √(log X) ≤ amplitude (modulus a X) (size a X) η 1 := by
    rw [amplitude,pow_one,scale,← mul_div_assoc,le_div_iff₀ hw']
    calc
      _ ≤ √(log X) * (η / 20 * √(log X)) := mul_le_mul_of_nonneg_left hu (sqrt_nonneg _)
      _ = η / 20 * log X := by rw [mul_left_comm,mul_self_sqrt hl'.le]
      _ ≤ _ := by
        have h' := le_mul_of_one_le_left hz hφ
        exact le_trans (show η / 20 * log X ≤ η / 10 * log (size a X) by nlinarith)
          (mul_le_mul_of_nonneg_left h' (by positivity))
  exact (sq_sqrt hl'.le).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _) heb _)

theorem order_exists (L s : ℕ) (hs : 0 < s) :
    ∃ k : ℕ, 0 < k ∧ 2*(L*(s*k)+1)+1 ≤ Fintype.card (Fin k → Dual.V s) := by
  let t := 4*L*s+3
  refine ⟨2*t,by unfold t;omega,?_⟩
  have he : (t+1)^2 ≤ 2^(2*t) := by
    rw [mul_comm 2 t,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=t)) _
  have hu : 2*(L*(s*(2*t))+1)+1 ≤ (t+1)^2 := by
    unfold t
    nlinarith [Nat.zero_le (L*s)]
  simp only [Dual.V,GCS.Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [← pow_mul]
  exact (hu.trans he).trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hs))

end Progressions.Diagnostic
