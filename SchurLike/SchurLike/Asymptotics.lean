import SchurLike.Main
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! The two asymptotic consequences of (2). Each exponent error is
given explicitly and its ratio to r tends to zero. -/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace SchurLike
variable {r m : ℕ}

def extra (m k : ℕ) := log (1 + (2 * radical m (k+1))⁻¹) / log 2
def correction (m r : ℕ) := ∑ i ∈ range r, extra m i

lemma extra_pow (m k : ℕ) : (2:ℝ) ^ extra m k = 1 + (2 * radical m (k+1))⁻¹ := by
  have h := log_pos (by norm_num : (1:ℝ)<2)
  have hr := radical_ge_one m (Nat.succ_pos k)
  have hp : 0 < radical m (k+1) := by linarith
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),extra,mul_div_cancel₀ _ h.ne',exp_log (by positivity)]

lemma bound_identity (m r : ℕ) :
    bound m r = (2:ℝ)^((r:ℝ)+correction m r) * (r.factorial:ℝ)^((m:ℝ)⁻¹) := by
  induction r with
  | zero => simp [correction]
  | succ r ih =>
    have h : correction m (r+1) = correction m r + extra m r := sum_range_succ _ _
    have h' : (2:ℝ) ^ (1+extra m r) * radical m (r+1) = factor m (r+1) := by
      have hr := radical_ge_one m (Nat.succ_pos r)
      have hp : 0 < radical m (r+1) := by linarith
      rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_one,extra_pow,factor]
      field_simp
      ring
    rw [bound_succ,ih,← h',h,Nat.cast_succ,add_add_add_comm (r:ℝ) 1,
      rpow_add (by norm_num : (0:ℝ)<2) ((r:ℝ)+correction m r),
      Nat.factorial_succ,Nat.cast_mul,mul_rpow (by positivity) (by positivity)]
    unfold radical
    ring

lemma correction_limit (hm : 1 ≤ m) :
    Tendsto (fun r : ℕ => correction m r / r) atTop (𝓝 0) := by
  have hp : Tendsto (fun k => radical m (k+1)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < (m:ℝ)⁻¹)).comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  have ht : Tendsto (fun k => 2 * radical m (k+1)) atTop atTop :=
    hp.const_mul_atTop (by norm_num)
  have h : Tendsto (extra m) atTop (𝓝 0) := by
    have h' := ((ht.inv_tendsto_atTop.const_add 1).log (by norm_num)).div_const (log 2)
    unfold extra
    simpa only [Pi.inv_def,add_zero,log_one,zero_div] using h'
  simpa only [div_eq_inv_mul,correction] using h.cesaro

theorem fixed_m (hm : 1 ≤ m) :
    ∃ e : ℕ → ℝ, Tendsto (fun r : ℕ => e r / r) atTop (𝓝 0) ∧
      ∀ r : ℕ, 1 ≤ r → (S m r : ℝ) ≤
        (2:ℝ)^((r:ℝ)+e r) * (r.factorial:ℝ)^((m:ℝ)⁻¹) := by
  refine ⟨correction m,correction_limit hm,fun r hr => ?_⟩
  exact (S_lt_bound hr hm).le.trans_eq (bound_identity _ _)

theorem growing_m (M : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 1 ≤ M r)
    (h : Tendsto (fun r : ℕ => (M r:ℝ) / log r) atTop atTop) :
    ∃ e : ℕ → ℝ, Tendsto (fun r : ℕ => e r / r) atTop (𝓝 0) ∧
      ∀ᶠ r : ℕ in atTop, (S (M r) r : ℝ) ≤ (3:ℝ)^((r:ℝ)+e r) := by
  let e (r : ℕ) := (log r / M r / log 3) * r
  have h3 := log_pos (by norm_num : (1:ℝ)<3)
  refine ⟨e,?_,?_⟩
  · have ht : Tendsto (fun r : ℕ => log r / M r / log 3) atTop (𝓝 0) := by
      simpa only [Pi.inv_def,inv_div,zero_div] using h.inv_tendsto_atTop.div_const (log 3)
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact (mul_div_cancel_right₀ _ (by positivity : (r:ℝ) ≠ 0)).symm
  filter_upwards [hm,eventually_gt_atTop 0] with r hm hr
  refine (S_lt_bound hr hm).le.trans ((bound_le_factorial _ _).trans ?_)
  have hi : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  rw [rpow_add (by norm_num : (0:ℝ)<3),rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (rpow_le_rpow (by positivity) hi (by positivity : 0 ≤ (M r:ℝ)⁻¹)).trans_eq ?_
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_rpow (by positivity),log_pow,log_rpow (by norm_num)]
  unfold e
  field_simp

end SchurLike
