import Early.RamseyExplicit
import Early.RamseyLimits

/-! Theorem 3.8 and Corollary 3.9. We use exactly the contributions
from (6) and the lower bound for (7) in RamseyTelescoping. Keeping
a fixed lower cutoff n₀ on the number of surviving colors suffices,
since their normalized mass tends to one. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace Early.Ramsey
variable {d n r : ℕ} {c : ℝ} {g : ℕ → ℝ}

lemma reward_tail (hd : 2 ≤ d) (hn : 3 ≤ n) (hr : n ≤ r)
    (h₀ : ∀ m, 0 < m → 0 ≤ g m)
    (h : ∀ m ≥ n, c * fact m ≤ prize g m) :
    c * (diagonalCoeff r d * survival r d n) ≤ totalReward g (diag r d) := by
  rw [totalReward_diag hd,← mass_sum hd hr (by omega : 1 ≤ n),mul_sum]
  have hu : Icc n r ⊆ Icc 3 r := Icc_subset_Icc hn le_rfl
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu
    (fun i hi _ => mul_nonneg (multiplicity_nonneg _ _ _) (prize_nonneg h₀ (mem_Icc.mp hi).1)))
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i (mem_Icc.mp hi).1) (multiplicity_nonneg _ _ _)

lemma reward_eventually (hd : 2 ≤ d) (hc : 0 < c)
    (h₀ : ∀ m, 0 < m → 0 ≤ g m)
    (h : ∀ᶠ m in atTop, (3*c/4) * fact m ≤ prize g m) :
    ∀ᶠ r in atTop, (c/2) * diagonalCoeff r d ≤ totalReward g (diag r d) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 3))
  have h₁ := (hn n le_rfl).2
  filter_upwards [eventually_ge_atTop n,(survival_tendsto hd n).eventually
    (Ioi_mem_nhds (by norm_num : (2:ℝ)/3 < 1))] with r hr hu
  apply le_trans _ (reward_tail hd h₁ hr h₀ (fun i hi => (hn i hi).1))
  change (2:ℝ)/3 < survival r d n at hu
  calc
    _ = (3*c/4) * (diagonalCoeff r d * (2/3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu.le (diagonalCoeff_pos _ _).le) (by positivity)

lemma prize_triWaste (m : ℕ) (hm : 3 ≤ m) :
    (3-Real.exp 1)*fact m ≤ prize triWaste m := by
  have hm' : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold prize triWaste
  linarith [mul_le_mul_of_nonneg_right (partialE_le m) (fact_pos m).le]

theorem theorem_3_8 (hd : 2 ≤ d) :
    ∀ᶠ r in atTop, ((3-Real.exp 1)/2)*diagonalCoeff r d ≤ waste (diag r d) := by
  have hc := sub_pos.mpr Real.exp_one_lt_three
  have hh : ∀ᶠ m in atTop, 3*(3-Real.exp 1)/4 * fact m ≤ prize triWaste m := by
    filter_upwards [eventually_ge_atTop 3] with m hm
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (fact_pos _).le)
      (prize_triWaste m hm)
  filter_upwards [reward_eventually hd hc triWaste_nonneg hh] with r hr
  exact hr.trans (waste_descends.total_le _)

def DiagonalUpper (d : ℕ) (a : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ r in atTop,
    (number r (d+2) (by omega):ℝ) ≤ a * diagonalCoeff r d * (1+e r)

lemma diagonal_of_gap (hd : 2 ≤ d) (hc : 0 < 3-c/2)
    (h : ∀ᶠ r in atTop, c/2 * diagonalCoeff r d ≤ gap (diag r d)) :
    DiagonalUpper d (3-c/2) := by
  let e (r : ℕ) := (ratio (diag r d)-3)/(3-c/2)
  refine ⟨e,?_,?_⟩
  · simpa only [sub_self,zero_div] using
      ((ratio_tendsto (by omega : 1 ≤ d)).sub_const 3).div_const (3-c/2)
  filter_upwards [h] with r hr
  rw [gap,main_closed,C_diag,R_diag] at hr
  have he : (3-c/2) * diagonalCoeff r d * (1+e r) =
      ratio (diag r d) * diagonalCoeff r d - c/2 * diagonalCoeff r d := by
    unfold e
    rw [mul_comm _ (diagonalCoeff r d),mul_assoc,mul_add,mul_div_cancel₀ _ hc.ne']
    ring
  rw [he]
  linarith

theorem corollary_3_9 (hd : 2 ≤ d) : DiagonalUpper d ((3+Real.exp 1)/2) := by
  rw [show (3+Real.exp 1)/2 = 3-(3-Real.exp 1)/2 by ring]
  apply diagonal_of_gap hd (by linarith [Real.exp_pos 1])
  filter_upwards [theorem_3_8 hd] with r hr
  exact hr.trans (waste_le_gap _)

theorem theorem_1_3_asymptotic :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ r in atTop,
      (number r 4 (by decide):ℝ) ≤ (3+Real.exp 1)/2 * (fact (2*r)/2^r) * (1+e r) := by
  simpa only [DiagonalUpper,coeff_two] using! corollary_3_9 (by decide : 2 ≤ 2)

end Early.Ramsey
