import Progressions.WTrick
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Sqrt
open Filter Real
noncomputable section
namespace Progressions

def level (a : ℝ) (X : ℕ) := ⌊a * log (log (log X))⌋₊
def modulus (a : ℝ) (X : ℕ) := primorial (level a X)
def size (a : ℝ) (X : ℕ) := X / modulus a X
def margin (N : ℕ) := N.sqrt + 1
def stepLimit (L N : ℕ) := ⌊log N ^ L⌋₊

theorem log_large (c : ℝ) : ∀ᶠ X : ℕ in atTop, c < log X :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop c)

theorem log_small (k : ℕ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, log X ^ k ≤ c * (X:ℝ)^s := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).def hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,log_large 0] with X hx hl
  simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hl.le k),
    abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg X) s)] using hx

theorem modulus_bound {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᶠ X : ℕ in atTop, (modulus a X : ℝ) ≤ log X ^ 4 := by
  have hh : ∀ᶠ X : ℕ in atTop, 1 < log (log X) :=
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_gt_atTop 1)
  filter_upwards [hh,log_large 1] with X hx hl
  have h := log_pos hx
  have he : (level a X:ℝ) ≤ log (log X) :=
    (Nat.floor_le (mul_pos ha h).le).trans
      ((mul_le_of_le_one_left h.le ha').trans (log_le_self (by linarith)))
  have hg : 0 < log X := by linarith
  apply (Nat.cast_le.mpr (primorial_le_four_pow (level a X))).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← log_le_log_iff (by positivity) (by positivity),
    log_pow,log_pow]
  norm_num
  exact (mul_le_mul he (log_le_self (by norm_num : (0:ℝ) ≤ 4)) (log_pos (by norm_num)).le
    (by linarith)).trans_eq (mul_comm _ _)

theorem size_sq {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᶠ X : ℕ in atTop, X ≤ (size a X)^2 := by
  filter_upwards [modulus_bound ha ha', log_small 8 (by norm_num : (0:ℝ)<1)
    (by norm_num : (0:ℝ)<1/4)] with X hw hl
  let W := modulus a X
  let N := size a X
  have hw' : 0 < W := primorial_pos _
  have he : 4 * W^2 ≤ X := by
    have h : (W:ℝ)^2 ≤ log X ^ 8 := (pow_le_pow_left₀ (Nat.cast_nonneg W) hw 2).trans_eq
      (by rw [← pow_mul])
    rw [rpow_one] at hl
    exact_mod_cast (show (4:ℝ)*(W:ℝ)^2 ≤ X by linarith)
  have hn : 4*W ≤ N := by
    apply (Nat.le_div_iff_mul_le hw').mpr
    rw [mul_assoc,← pow_two]
    exact he
  have hn' : 1 ≤ N := by omega
  have hu : X < (N+1)*W := (Nat.div_lt_iff_lt_mul hw').mp (Nat.lt_succ_self _)
  calc
    _ ≤ (N+1)*W := hu.le
    _ ≤ (2*N)*W := Nat.mul_le_mul_right W (by omega)
    _ = N*(2*W) := by ring
    _ ≤ N*N := Nat.mul_le_mul_left N (by omega)
    _ = _ := (pow_two N).symm

theorem size_large {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Tendsto (size a) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [size_sq ha ha',eventually_ge_atTop (n^2)] with X he hx
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) (hx.trans he)

theorem size_log {X N : ℕ} (hx : 1 < X) (hn : X ≤ N^2) : log X ≤ 2 * log N := by
  have h := Real.log_le_log (show (0:ℝ) < X by positivity)
    (show (X:ℝ) ≤ (N:ℝ)^2 by exact_mod_cast hn)
  simpa [log_pow] using h

theorem margin_four {X N : ℕ} (h : X ≤ N^2) : (X:ℝ) ≤ (margin N:ℝ)^4 := by
  have he : N ≤ margin N ^ 2 := (Nat.lt_succ_sqrt' N).le
  exact_mod_cast h.trans ((Nat.pow_le_pow_left he 2).trans_eq (by rw [← pow_mul] ))

theorem log_margin {a ε : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (he : 0 < ε) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, log X ^ k < (margin (size a X):ℝ)^ε := by
  filter_upwards [size_sq ha ha',log_small k (by positivity : (0:ℝ) < ε/4)
    (by norm_num : (0:ℝ) < 1/2),eventually_gt_atTop 0] with X hx hl hp
  apply hl.trans_lt
  apply lt_of_lt_of_le (show (1:ℝ)/2 * (X:ℝ)^(ε/4) < (X:ℝ)^(ε/4) by
    exact mul_lt_of_lt_one_left (by positivity) (by norm_num))
  have h := rpow_le_rpow (by positivity) (margin_four hx) (by positivity : 0 ≤ ε/4)
  rwa [← rpow_natCast_mul (by positivity : 0 ≤ (margin (size a X):ℝ)),
    show ((4:ℕ):ℝ)*(ε/4)=ε by norm_num;ring] at h

theorem step_bound {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (L : ℕ) :
    ∀ᶠ X : ℕ in atTop, ((modulus a X * stepLimit L (size a X):ℕ):ℝ) ≤ log X ^ (4+L) := by
  filter_upwards [modulus_bound ha ha',(size_large ha ha').eventually (log_large 1),
    (size_large ha ha').eventually (eventually_gt_atTop 0)]
    with X hw hl hp
  have hl' : 0 < log (size a X) := by linarith
  rw [Nat.cast_mul,pow_add]
  exact mul_le_mul hw ((Nat.floor_le (pow_nonneg hl'.le L)).trans
    (pow_le_pow_left₀ hl'.le (log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.div_le_self _ _))) L)) (by positivity) (by positivity)

end Progressions
