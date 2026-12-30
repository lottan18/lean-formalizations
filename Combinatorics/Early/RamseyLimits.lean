import Early.RamseyTelescoping
import Early.RamseyClosed
import Mathlib.Analysis.Complex.ExponentialBounds
/-! Limits used in Corollary 3.6 and Theorems 3.8 and 7.1.
Here k = d+2 is fixed and the number r of colors tends to infinity. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace Early.Ramsey
variable {d r : ℕ}

lemma partialE_tendsto : Tendsto partialE atTop (𝓝 (Real.exp 1)) := by
  have h : HasSum (fun n => 1/fact n) (Real.exp 1) := by
    simpa only [one_pow,Real.exp_eq_exp_ℝ,fact] using NormedSpace.expSeries_div_hasSum_exp (1:ℝ)
  exact h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

lemma partialE_le (r : ℕ) : partialE r ≤ Real.exp 1 := by
  apply ge_of_tendsto partialE_tendsto
  filter_upwards [eventually_ge_atTop r] with n hn
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hn))
    (fun i _ _ => one_div_nonneg.mpr (fact_pos _).le)

lemma fact_tendsto : Tendsto fact atTop atTop := by
  apply tendsto_atTop_mono (f:=fun r : ℕ => (r:ℝ)) _ tendsto_natCast_atTop_atTop
  intro r
  unfold fact
  exact_mod_cast Nat.self_le_factorial r

lemma rd_tendsto (hd : 0 < d) (n : ℕ) :
    Tendsto (fun r : ℕ => ((r*d-n:ℕ):ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp (f:=fun r : ℕ => r*d-n)
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (n+b)] with r hr
  have := Nat.le_mul_of_pos_right r hd
  omega

lemma survival_tendsto (hd : 2 ≤ d) (n : ℕ) :
    Tendsto (fun r => survival r d n) atTop (𝓝 1) := by
  induction n with
  | zero => simp only [survival_zero]; exact tendsto_const_nhds
  | succ n ih =>
    have h := ((ih.mul_const (n:ℝ)).mul_const ((d:ℝ)-1)).div_atTop
      (rd_tendsto (by omega : 0 < d) n)
    have he := ih.sub h
    rw [sub_zero] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop n,eventually_gt_atTop 0] with r hr hr'
    rw [← survival_drop hd hr' hr,sub_sub_cancel]

lemma ratio_diag_eq (hr : 1 ≤ r) (d : ℕ) :
    ratio (diag r d) = 3 + ((d:ℝ)-1)/(((r*d-d:ℕ):ℝ)+1) := by
  have hd : d ≤ r*d := Nat.le_mul_of_pos_left d hr
  have hp : 0 < (r:ℝ)*d-d+1 := by
    have ht : (d:ℝ) ≤ (r:ℝ)*d := by exact_mod_cast hd
    linarith
  simp only [ratio,share,diag_apply,size_diag,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub hd,Nat.cast_mul]
  rw [← mul_div_assoc]
  apply mul_right_cancel₀ hp.ne'
  rw [add_mul,add_mul 3,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne']
  ring

lemma ratio_tendsto (hd : 1 ≤ d) :
    Tendsto (fun r => ratio (diag r d)) atTop (𝓝 3) := by
  have h₀ : Tendsto (fun r : ℕ => ((r*d-d:ℕ):ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono _ (rd_tendsto hd d)
    intro n
    exact le_add_of_nonneg_right zero_le_one
  have h := tendsto_const_nhds (x:=(3:ℝ)) |>.add (h₀.const_div_atTop ((d:ℝ)-1))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact (ratio_diag_eq hr d).symm

theorem corollary_3_6 (hd : 1 ≤ d) :
    Tendsto (fun r => mainTerm (diag r d) / diagonalCoeff r d) atTop (𝓝 3) := by
  apply (ratio_tendsto hd).congr
  intro r
  rw [main_closed,C_diag,mul_div_cancel_right₀ _ (diagonalCoeff_pos _ _).ne']

end Early.Ramsey
