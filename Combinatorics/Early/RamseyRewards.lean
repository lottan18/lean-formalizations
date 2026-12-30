import Early.RamseyBranches
import Early.RamseyTriangle

/-! Theorem 3.7, branch counting. We apply the same argument both
to the waste function and, for §7, to the actual gap. The distinguished
coordinate i is the last to decrease from 4 to 3. The retained colors
form S, the complement of the j depleted colors in the paper. -/

noncomputable section
open Finset
namespace Early.Ramsey
variable {r : ℕ} {S T : Finset (Fin r)} {x : State r} {i j : Fin r}

def branch (S : Finset (Fin r)) (i : Fin r) : State r :=
  fun l => if l = i then 2 else mark S l

@[simp] lemma branch_self (S : Finset (Fin r)) (i) : branch S i i = 2 := by simp [branch]
lemma mark_le_one (S : Finset (Fin r)) (i) : mark S i ≤ 1 := by
  unfold mark
  split <;> decide

lemma branch_active (hi : i ∈ S) : active (branch S i) = S := by
  ext l
  by_cases hl : l = i
  · subst l; simp [hi]
  by_cases hn : l ∈ S <;> simp [branch,hl,hn]

lemma down_branch (hi : i ∈ S) : down (branch S i) i = mark S := by
  funext l
  by_cases hl : l = i
  · subst l; simp [hi]
  simp [hl,branch]

lemma branch_unique (hi : i ∈ S) (hj : j ∈ T) (h : branch S i = branch T j) :
    S = T ∧ i = j := by
  have he := congrArg active h
  rw [branch_active hi,branch_active hj] at he
  refine ⟨he,?_⟩
  by_contra hn
  have hl : branch T j i ≤ 1 := by
    unfold branch
    rw [if_neg hn]
    exact mark_le_one _ _
  rw [← h,branch_self] at hl
  omega

/-- The triangle value and one copy of the additive term at the parent. -/
def prize (g : ℕ → ℝ) (n : ℕ) : ℝ := (n:ℝ)-2 + g n

def eligible (r : ℕ) := (univ : Finset (Finset (Fin r))).filter fun T => 3 ≤ T.card

def totalReward (g : ℕ → ℝ) (x : State r) :=
  ∑ S ∈ eligible r, ∑ i ∈ S, prize g S.card * ways x (branch S i)

def payment (g : ℕ → ℝ) (x : State r) :=
  ∑ S ∈ eligible r, ∑ i ∈ S, if branch S i = x then prize g S.card else 0

lemma reward_step (g : ℕ → ℝ) :
    Branches (totalReward g : State r → ℝ) (payment g) :=
  Branches.sum _ fun S _ => Branches.sum _ fun i _ =>
    Branches.point (branch S i) (prize g S.card)

lemma payment_branch (g : ℕ → ℝ) (hs : S ∈ eligible r) (hi : i ∈ S) :
    payment g (branch S i) = prize g S.card := by
  rw [payment,sum_eq_single_of_mem S hs,sum_eq_single_of_mem i hi,if_pos rfl]
  · intro j hj hji
    exact if_neg fun he => hji (branch_unique hj hi he).2
  intro T _ hne
  apply sum_eq_zero
  intro j hj
  exact if_neg fun he => hne (branch_unique hj hi he).1

lemma payment_none (g : ℕ → ℝ)
    (h : ∀ S ∈ eligible r, ∀ i ∈ S, branch S i ≠ x) : payment g x = 0 :=
  sum_eq_zero fun S hs => sum_eq_zero fun i hi => if_neg (h S hs i hi)

lemma reward_zero (g : ℕ → ℝ)
    (h : ∀ S ∈ eligible r, ∀ i ∈ S, ¬ branch S i ≤ x) : totalReward g x = 0 := by
  unfold totalReward
  exact sum_eq_zero fun S hs => sum_eq_zero fun i hi => by rw [ways,if_neg (h S hs i hi),mul_zero]

lemma reward_mark (g : ℕ → ℝ) (T : Finset (Fin r)) : totalReward g (mark T) = 0 := by
  apply reward_zero
  intro S _ i _ h
  have hu := (h i).trans (mark_le_one T i)
  rw [branch_self] at hu
  exact (by decide : ¬ (2:ℕ) ≤ 1) hu

structure Descends (F : State r → ℝ) (g : ℕ → ℝ) : Prop where
  nonneg (x : State r) : 0 ≤ F x
  step (x : State r) (ha : 2 ≤ (active x).card) :
    (∑ i ∈ active x, F (down x i)) + ((active x).card:ℝ) - 2 ≤ F x
  base (S : Finset (Fin r)) (hs : 0 < S.card) : F (mark S) = g S.card

lemma waste_descends : Descends (waste : State r → ℝ) triWaste :=
  ⟨waste_nonneg,fun _ h => (waste_step h).ge,fun S h => (mark_accounts S h).2⟩

lemma gap_descends : Descends (gap : State r → ℝ) triGap :=
  ⟨gap_nonneg,fun _ h => gap_step h,mark_gap⟩

variable {F : State r → ℝ} {g : ℕ → ℝ}

def remainder (F : State r → ℝ) (g : ℕ → ℝ) (x : State r) := F x - totalReward g x

lemma Descends.remainder_step (h : Descends F g) (hu : 2 ≤ (active x).card) :
    (∑ i ∈ active x, remainder F g (down x i)) + ((active x).card:ℝ) - 2 ≤
      remainder F g x + payment g x := by
  unfold remainder
  rw [sum_sub_distrib,reward_step g x]
  linarith [h.step x hu]

lemma Descends.remainder_nonneg (h : Descends F g) (x : State r) : 0 ≤ remainder F g x := by
  induction x using state_induction with
  | step x ih =>
    by_cases hu : 2 ≤ (active x).card
    · have hr := h.remainder_step hu
      by_cases hb : ∃ S ∈ eligible r, ∃ i ∈ S, branch S i = x
      · obtain ⟨S,hs,i,hi,rfl⟩ := hb
        have ha := branch_active hi
        have hj : i ∈ active (branch S i) := ha.symm ▸ hi
        have h₁ := single_le_sum (f:=fun j => remainder F g (down (branch S i) j)) ih hj
        have h₂ : remainder F g (down (branch S i) i) = g S.card := by
          rw [down_branch hi,remainder,reward_mark,h.base S (card_pos.mpr ⟨i,hi⟩),sub_zero]
        rw [h₂] at h₁
        rw [payment_branch g hs hi,prize,ha] at hr
        rw [ha] at h₁
        linarith
      push Not at hb
      have hz : 2 ≤ ((active x).card:ℝ) := by exact_mod_cast hu
      rw [payment_none g hb] at hr
      linarith [sum_nonneg ih]
    have he : totalReward g x = 0 := by
      apply reward_zero
      intro S hs i hi ht
      have hS := (mem_filter.mp hs).2
      have hl := card_le_card (active_mono ht)
      rw [branch_active hi] at hl
      omega
    rw [remainder,he,sub_zero]
    exact h.nonneg _

lemma Descends.total_le (h : Descends F g) (x : State r) : totalReward g x ≤ F x :=
  sub_nonneg.mp (h.remainder_nonneg x)

end Early.Ramsey
