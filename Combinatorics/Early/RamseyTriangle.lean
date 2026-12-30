import Early.RamseyPaths

/-! Proposition 2.8 and Proposition 5.1. The partial exponential sum
includes the indices 0 through r. The step from r to r+1 inserts
r−1 as in the second line of the proof of Proposition 5.1. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace Early.Ramsey
variable {r n : ℕ}

def partialE (n : ℕ) : ℝ := ∑ i ∈ range (n+1), 1/fact i
def triWaste (n : ℕ) := (3-partialE n) * fact n - 1
def triangle (r : ℕ) := (number r 3 (by decide):ℝ)
def triGap (r : ℕ) := 3*fact r - triangle r

lemma partialE_succ (n : ℕ) : partialE (n+1) = partialE n + 1/fact (n+1) :=
  sum_range_succ _ _

lemma triWaste_one : triWaste 1 = 0 := by
  norm_num [triWaste,partialE,sum_range_succ]

lemma triWaste_succ (n : ℕ) :
    triWaste (n+1) = (n+1:ℝ)*triWaste n + (n+1:ℝ) - 2 := by
  have hf := fact_pos n
  rw [triWaste,partialE_succ,triWaste,fact_succ]
  field_simp
  ring

lemma mark_accounts (S : Finset (Fin r)) (hs : 0 < S.card) :
    mainTerm (mark S) = 3 * fact S.card ∧ waste (mark S) = triWaste S.card := by
  by_cases h : S.card = 1
  · have hu : (active (mark S)).card ≤ 1 := by rw [active_mark,h]
    rw [main_small hu,waste_small hu,size_mark,h,triWaste_one,fact_one]
    norm_num
  have hu : 2 ≤ (active (mark S)).card := by rw [active_mark]; omega
  have ih (i) (hi : i ∈ S) :
      mainTerm (down (mark S) i) = 3*fact (S.card-1) ∧
      waste (down (mark S) i) = triWaste (S.card-1) := by
    rw [down_mark,← card_erase_of_mem hi]
    exact mark_accounts (S.erase i) (by rw [card_erase_of_mem hi]; omega)
  rw [main_step hu,waste_step hu,active_mark,sum_congr rfl (fun i hi => (ih i hi).1),
    sum_congr rfl (fun i hi => (ih i hi).2),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have he := triWaste_succ (S.card-1)
  rw [Nat.sub_add_cancel hs,Nat.cast_sub hs,Nat.cast_one,sub_add_cancel] at he
  rw [fact_pred hs,he]
  constructor <;> ring
termination_by S.card
decreasing_by rw [card_erase_of_mem hi]; omega

theorem proposition_5_1 (hr : 1 ≤ r) : waste (diag r 1) = (3-partialE r)*fact r-1 := by
  simpa [triWaste] using (mark_accounts (univ : Finset (Fin r)) (by simpa using (show 0 < r from hr))).2

lemma mark_gap (S : Finset (Fin r)) (hs : 0 < S.card) :
    gap (mark S) = triGap S.card := by
  rw [gap,(mark_accounts S hs).1,R_mark S hs]
  rfl

lemma triWaste_le_gap (hr : 1 ≤ r) : triWaste r ≤ triGap r := by
  let S := (univ : Finset (Fin r))
  have hs : 0 < S.card := by simpa [S] using (show 0 < r from hr)
  have h := waste_le_gap (mark S)
  rw [(mark_accounts S hs).2,mark_gap S hs] at h
  simpa [S] using h

theorem proposition_2_8 (hr : 1 ≤ r) :
    (number r 3 (by decide):ℝ) ≤ partialE r * fact r + 1 := by
  have h := triWaste_le_gap hr
  unfold triWaste triGap triangle at h
  linarith

end Early.Ramsey
