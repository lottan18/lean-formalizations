import Early.RamseyNumbers

/-! Definition 3.1 and Proposition 3.2, with the number and sum of
active coordinates as the induction parameters. We continue to apply
the recursion for two colors, down to a single positive coordinate.
This yields exactly the binomial initial value, verified below. -/

noncomputable section
open Finset
namespace Early.Ramsey
variable {r s : ℕ} {x : State r} {y : State s}

def accounts (x : State r) : ℕ × ℕ :=
  if (active x).card ≤ 1 then (size x + 2,0)
  else (∑ i ∈ (active x).attach, accounts (down x i.val)) + (0,(active x).card-2)
termination_by size x
decreasing_by exact size_down_lt i.property

def mainTerm (x : State r) : ℝ := (accounts x).1
def waste (x : State r) : ℝ := (accounts x).2
def gap (x : State r) : ℝ := mainTerm x - R x

lemma main_small (h : (active x).card ≤ 1) : mainTerm x = size x + (2:ℝ) := by
  rw [mainTerm,accounts,if_pos h]
  simp

lemma waste_small (h : (active x).card ≤ 1) : waste x = 0 := by
  rw [waste,accounts,if_pos h]
  simp

lemma main_step (h : 2 ≤ (active x).card) :
    mainTerm x = ∑ i ∈ active x, mainTerm (down x i) := by
  unfold mainTerm
  rw [accounts,if_neg (by omega)]
  simp only [Prod.fst_add,Prod.fst_sum,add_zero,Nat.cast_sum]
  exact sum_attach _ (fun i => ((accounts (down x i)).1:ℝ))

lemma waste_step (h : 2 ≤ (active x).card) :
    waste x = (∑ i ∈ active x, waste (down x i)) + ((active x).card:ℝ) - 2 := by
  unfold waste
  rw [accounts,if_neg (by omega)]
  simp only [Prod.snd_add,Prod.snd_sum,Nat.cast_add,Nat.cast_sum,Nat.cast_sub h,Nat.cast_ofNat,
    ← add_sub_assoc]
  congr 2
  exact sum_attach _ (fun i => ((accounts (down x i)).2:ℝ))

lemma waste_nonneg (x : State r) : 0 ≤ waste x := Nat.cast_nonneg _


lemma state_induction {P : State r → Prop}
    (step : ∀ x, (∀ i ∈ active x, P (down x i)) → P x) (x : State r) : P x :=
  step x fun _ _hi => state_induction step _
termination_by size x
decreasing_by exact size_down_lt _hi

lemma gap_step (h : 2 ≤ (active x).card) :
    (∑ i ∈ active x, gap (down x i)) + ((active x).card:ℝ) - 2 ≤ gap x := by
  unfold gap
  rw [sum_sub_distrib,main_step h]
  linarith [R_recur x]

theorem waste_le_gap (x : State r) : waste x ≤ gap x := by
  induction x using state_induction with
  | step x ih =>
    by_cases h : 2 ≤ (active x).card
    · rw [waste_step h]
      apply le_trans _ (gap_step h)
      gcongr with i hi
      exact ih i hi
    have h' : (active x).card ≤ 1 := by omega
    rw [waste_small h',gap,main_small h']
    have hr := R_recur x
    rcases eq_or_lt_of_le h' with he | he
    · obtain ⟨i,hi⟩ := card_eq_one.mp he
      have hi' : i ∈ active x := by simp [hi]
      have hh := (waste_nonneg _).trans (ih i hi')
      have hx' := (card_le_card (active_down_subset x i)).trans h'
      rw [gap,main_small hx'] at hh
      rw [hi,sum_singleton,card_singleton,Nat.cast_one] at hr
      rw [← size_down hi',Nat.cast_add,Nat.cast_one]
      linarith
    have he' := card_eq_zero.mp (by omega : (active x).card = 0)
    rw [he',sum_empty,card_empty,Nat.cast_zero] at hr
    linarith [Nat.cast_nonneg (α:=ℝ) (size x)]

theorem proposition_3_2 (x : State r) : (R x:ℝ) ≤ mainTerm x - waste x := by
  have h := waste_le_gap x
  unfold gap at h
  linarith

lemma gap_nonneg (x : State r) : 0 ≤ gap x := (waste_nonneg x).trans (waste_le_gap x)

lemma waste_two (x : State r) (h : (active x).card ≤ 2) : waste x = 0 := by
  induction x using state_induction with
  | step x ih =>
    rcases eq_or_lt_of_le h with he|he
    · rw [waste_step he.ge, sum_eq_zero (fun i hi => ih i hi
        ((card_le_card (active_down_subset x i)).trans h)),he]
      norm_num
    exact waste_small (by omega)

end Early.Ramsey
