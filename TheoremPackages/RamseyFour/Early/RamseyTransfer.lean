import Early.RamseyAsymptotic

/-! Section 7. Here the function on each branch is the true gap,
mainTerm − R. The improvement for triangles propagates by the original
pigeonhole recurrence. In particular the coefficient in Corollary 7.2
uses the exact value 66 − R₄(3) and needs no input about R₄(3).
The independent numerical result R₄(3) ≤ 62 cited in the paper is
not used or proved in this file. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace Early.Ramsey

variable {d n r : ℕ} {c : ℝ}

lemma gap_tri_nonneg (n : ℕ) (hn : 0 < n) : 0 ≤ triGap n :=
  (triWaste_nonneg n hn).trans (triWaste_le_gap hn)

lemma triGap_step (hn : 1 ≤ n) :
    (n+1:ℝ)*triGap n + (n+1:ℝ) - 2 ≤ triGap (n+1) := by
  let S := (univ : Finset (Fin (n+1)))
  have hs : S.card = n+1 := by simp [S]
  have hu : 2 ≤ (active (mark S)).card := by rw [active_mark,hs]; omega
  have hi (i) (hi : i ∈ S) : gap (down (mark S) i) = triGap n := by
    rw [down_mark,mark_gap _ (by rw [card_erase_of_mem hi,hs]; omega),
      card_erase_of_mem hi,hs,Nat.add_sub_cancel]
  have h := gap_step hu
  rw [active_mark,sum_congr rfl hi,sum_const,nsmul_eq_mul,mark_gap S (by omega),
    hs,Nat.cast_succ] at h
  exact h

/-- Equation (9), with the little-oh factor written out. -/
def TriangleUpper (c : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ r in atTop,
    triangle r ≤ (3-c)*fact r*(1+e r)

lemma TriangleUpper.nonneg (h : TriangleUpper c) : 0 ≤ 3-c := by
  obtain ⟨e,he,hb⟩ := h
  obtain ⟨r,hr,hr'⟩ := (hb.and (he.eventually (Ioi_mem_nhds (by norm_num : (-1:ℝ)<0)))).exists
  change -1 < e r at hr'
  have hz := (show 0 ≤ triangle r by unfold triangle; positivity).trans hr
  exact nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left hz (by linarith : 0 < 1+e r)) (fact_pos _)

theorem theorem_7_1 (hd : 2 ≤ d) (hc : 0 < c) (h : TriangleUpper c) :
    DiagonalUpper d (3-c/2) := by
  apply diagonal_of_gap hd (by linarith [h.nonneg])
  obtain ⟨e,he,hb⟩ := h
  have ht : Tendsto (fun r => (3-c)*e r) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul (3-c)
  have hp : ∀ᶠ n in atTop, 3*c/4 * fact n ≤ prize triGap n := by
    filter_upwards [hb,ht.eventually (Iio_mem_nhds (show 0 < c/4 by positivity)),
      eventually_ge_atTop 2] with n hn hu hn'
    change (3-c)*e n < c/4 at hu
    have hn₀ : (2:ℝ) ≤ n := by exact_mod_cast hn'
    unfold prize triGap
    linarith [mul_le_mul_of_nonneg_right hu.le (fact_pos n).le]
  filter_upwards [reward_eventually hd hc gap_tri_nonneg hp] with r hr
  exact hr.trans (gap_descends.total_le _)

def deficit := 66 - triangle 4

lemma deficit_nonneg : 0 ≤ deficit := by
  have h := proposition_2_8 (by decide : 1 ≤ 4)
  unfold deficit triangle
  norm_num [partialE,sum_range_succ,fact,Nat.factorial] at h
  exact sub_nonneg.mpr (by exact_mod_cast h)

lemma gap_improvement (hn : 4 ≤ n) :
    triWaste n + deficit / 24 * fact n ≤ triGap n := by
  induction n,hn using Nat.le_induction with
  | base =>
    unfold triWaste triGap deficit
    norm_num [partialE,sum_range_succ,fact,Nat.factorial]
    linarith
  | succ n hn ih =>
    rw [triWaste_succ,fact_succ]
    have hu := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (n:ℝ)+1)
    linarith [triGap_step (by omega : 1 ≤ n)]

theorem equation_8 (hn : 4 ≤ n) :
    (number n 3 (by decide):ℝ) ≤ (Real.exp 1 - deficit / 24)*fact n + 1 := by
  have h := gap_improvement hn
  unfold triWaste triGap triangle at h
  linarith [mul_le_mul_of_nonneg_right (partialE_le n) (fact_pos n).le]

theorem corollary_7_2 (hd : 2 ≤ d) :
    DiagonalUpper d ((3+Real.exp 1)/2 - deficit/48) := by
  let c := 3-Real.exp 1 + deficit/24
  have hc : 0 < c := by unfold c; linarith [Real.exp_one_lt_three,deficit_nonneg]
  have hd' : deficit ≤ 66 := sub_le_self _ (by unfold triangle; positivity)
  have hc' : 0 < 3-c/2 := by unfold c; linarith [Real.exp_pos 1]
  have he : (3+Real.exp 1)/2 - deficit/48 = 3-c/2 := by unfold c; ring
  rw [he]
  apply diagonal_of_gap hd hc'
  have hp : ∀ᶠ n in atTop, 3*c/4 * fact n ≤ prize triGap n := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    apply le_trans (mul_le_mul_of_nonneg_right (by linarith : 3*c/4 ≤ c) (fact_pos _).le)
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hh := equation_8 hn
    unfold prize triGap triangle c
    linarith
  filter_upwards [reward_eventually hd hc gap_tri_nonneg hp] with r hr
  exact hr.trans (gap_descends.total_le _)

end Early.Ramsey
