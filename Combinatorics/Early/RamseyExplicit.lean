import Early.RamseyTelescoping
import Early.RamseyMainBound
/-! The explicit part of Theorem 1.3. The term giving the displayed
correction is the one with three surviving coordinates, n = 3, or
j = r−3 in (6). The sentence after Theorem 3.7 refers to j = 0. -/

noncomputable section
open Finset
namespace Early.Ramsey
variable {r : ℕ}

lemma triWaste_nonneg (n : ℕ) (hn : 0 < n) : 0 ≤ triWaste n := by
  have h := waste_nonneg (diag n 1)
  rw [proposition_5_1 hn] at h
  exact h

lemma prize_nonneg {g : ℕ → ℝ} (h : ∀ n, 0 < n → 0 ≤ g n) {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ prize g n := by
  have h₁ : (3:ℝ) ≤ n := by exact_mod_cast hn
  unfold prize
  linarith [h n (by omega)]

lemma prize_three : prize triWaste 3 = 2 := by
  norm_num [prize,triWaste,partialE,fact,sum_range_succ,Nat.factorial]

lemma waste_three (hr : 3 ≤ r) :
    multiplicity r 2 3 * 2 ≤ waste (diag r 2) := by
  apply le_trans _ (waste_descends.total_le _)
  rw [totalReward_diag (by decide),← prize_three]
  exact single_le_sum (fun i hi => mul_nonneg (multiplicity_nonneg r 2 i)
      (prize_nonneg triWaste_nonneg (mem_Icc.mp hi).1)) (mem_Icc.mpr ⟨le_rfl,hr⟩)

lemma correction (hr : 3 ≤ r) :
    multiplicity r 2 3 * 2 = diagonalCoeff r 2 * (2*((r:ℝ)-2)/((2*r-1)*(2*r-3))) := by
  have h₀ := survival_zero r 2
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  have h₁ := survival_step (d:=2) (n:=0) (by decide) (by omega : 0 < r) (by omega)
  have h₂ := survival_step (d:=2) (n:=1) (by decide) (by omega : 0 < r) (by omega)
  have h₃ := survival_step (d:=2) (n:=2) (by decide) (by omega : 0 < r) (by omega)
  have h₄ := survival_drop (d:=2) (n:=3) (by decide) (by omega : 0 < r) hr
  have hm := normalized_multiplicity (by decide : 2 ≤ 2) hr (by decide)
  rw [h₄,h₃,h₂,h₁,h₀] at hm
  have hf : fact 3 = 6 := by norm_num [fact,Nat.factorial]
  rw [hf] at hm
  simp only [Nat.sub_zero,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_sub (by omega : 2 ≤ r),
    Nat.cast_sub (by omega : 1 ≤ r*2),Nat.cast_sub (by omega : 2 ≤ r*2),
    Nat.cast_sub (by omega : 3 ≤ r*2),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hm
  have hu : 0 < (r:ℝ) := by linarith
  have hp : 0 < (r:ℝ)*2-1 := by linarith
  have hq : 0 < (r:ℝ)*2-2 := by linarith
  have ht : 0 < (r:ℝ)*2-3 := by linarith
  rw [mul_comm 2 (r:ℝ)]
  calc
    _ = multiplicity r 2 3 * 6 / 3 := by ring
    _ = _ := by rw [hm]
                field_simp [hp.ne',hq.ne',ht.ne',ne_of_gt (by linarith : 0 < (r:ℝ)-1),ne_of_gt (by linarith : 0 < 2*(r:ℝ)-1),
                  ne_of_gt (by linarith : 0 < 2*(r:ℝ)-2),ne_of_gt (by linarith : 0 < 2*(r:ℝ)-3)]
                ring

lemma correction_le (hr : 2 ≤ r) :
    diagonalCoeff r 2 * (2*((r:ℝ)-2)/((2*r-1)*(2*r-3))) ≤ waste (diag r 2) := by
  rcases eq_or_lt_of_le hr with h|h
  · subst r
    simpa using waste_nonneg (diag 2 2)
  rw [← correction h]
  exact waste_three h

lemma coeff_two (r : ℕ) : diagonalCoeff r 2 = fact (2*r)/2^r := by
  rw [diagonalCoeff,Nat.mul_comm,show fact 2 = 2 by norm_num [fact,Nat.factorial]]

theorem theorem_1_3_explicit (hr : 2 ≤ r) :
    (number r 4 (by decide):ℝ) ≤
      fact (2*r)/2^r * (10/3 - 2*((r:ℝ)-2)/((2*r-1)*(2*r-3))) := by
  rw [← coeff_two,← show R (diag r 2) = number r 4 (by decide) from R_diag _ _]
  apply (proposition_3_2 _).trans
  have hm := diagonal_main hr 2
  norm_num at hm
  linarith [correction_le hr]

end Early.Ramsey
