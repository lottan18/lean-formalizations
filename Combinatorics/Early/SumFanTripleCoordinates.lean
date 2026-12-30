import Early.SumFanPieces

/-! # Three consecutive rays

Resolve the point on the middle ray in the two outer directions,
multiplying both coefficients by the positive difference of slopes.
This avoids division, including the choice of an orientation for
the second coordinate. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Fan.Rows
variable {B : Finset ℝ} {v : ℝ → ℝ} {n : ℕ} (R : Rows v B n)
variable {i : ℕ} {u w : ℝ}

def tripleWidth (i : ℕ) := R.slope (i+2) - R.slope i
def tripleLeft (i : ℕ) := (R.slope (i+2) - R.slope (i+1)) * R.low (i+1)
def tripleRight (i : ℕ) := (R.slope (i+1) - R.slope i) * R.low (i+1)

theorem tripleWidth_pos (hi : i+2 ≤ n) : 0 < R.tripleWidth i :=
  sub_pos.mpr (R.lt (by omega : i < i+2) hi)

theorem tripleLeft_pos (hi : i+2 ≤ n) : 0 < R.tripleLeft i := by
  have ht : i+1 ≤ n := by omega
  exact mul_pos (sub_pos.mpr (R.lt (Nat.lt_succ_self _) hi)) (R.positive ht (R.low_mem ht))

theorem tripleRight_pos (hi : i+2 ≤ n) : 0 < R.tripleRight i := by
  have ht : i+1 ≤ n := by omega
  exact mul_pos (sub_pos.mpr (R.lt (Nat.lt_succ_self _) ht)) (R.positive ht (R.low_mem ht))

theorem tripleMiddle (hm : ∀ i, 0 < i → i < n → (R.row i).card = 1)
    (hi : i+2 ≤ n) {y : ℝ} (hy : y ∈ R.row (i+1)) : y = R.low (i+1) :=
  card_le_one.mp (hm (i+1) (by omega) hi).le y hy _ (R.low_mem (by omega))

theorem tripleValue (hi : i+2 ≤ n) (hu : u ∈ R.row i) (hw : w ∈ R.row (i+2)) :
    v (u+w) = R.slope i * u + R.slope (i+2) * w := by
  have hi' : i ≤ n := by omega
  rw [R.add _ (R.sub hi' hu) _ (R.sub hi hw),R.val hi' hu,R.val hi hw]

theorem tripleGapLeft (hm : ∀ i, 0 < i → i < n → (R.row i).card = 1)
    (hi : i+2 ≤ n) (hu : u ∈ R.row i) (hw : w ∈ R.row (i+2))
    (hg : u+w ∈ R.gap i) :
    R.low i < u ∧ R.tripleWidth i * w = R.tripleRight i := by
  obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp hg
  have hi' : i ≤ n := by omega
  have hj : i+1 ≤ n := by omega
  have hv := congrArg v he
  rw [R.add _ (R.sub hi' ha) _ (R.sub hj hb),R.val hi' ha,R.val hj hb,
    R.tripleValue hi hu hw] at hv
  rw [R.tripleMiddle hm hi hb] at he hv
  have ha' : R.tripleWidth i * (u-a) = R.tripleLeft i := by
    unfold tripleWidth tripleLeft
    linarith [congrArg (R.slope (i+2) * ·) he]
  constructor
  · have hp : 0 < u-a := pos_of_mul_pos_right (ha'.symm ▸ R.tripleLeft_pos hi)
      (R.tripleWidth_pos hi).le
    exact (R.low_le hi' ha).trans_lt (sub_pos.mp hp)
  · unfold tripleWidth tripleRight
    linarith [congrArg (R.slope i * ·) he]

theorem tripleGapRight (hm : ∀ i, 0 < i → i < n → (R.row i).card = 1)
    (hi : i+2 ≤ n) (hu : u ∈ R.row i) (hw : w ∈ R.row (i+2))
    (hg : u+w ∈ R.gap (i+1)) :
    R.low (i+2) < w ∧ R.tripleWidth i * u = R.tripleLeft i := by
  obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp hg
  have hj : i+1 ≤ n := by omega
  have hv := congrArg v he
  rw [R.add _ (R.sub hj ha) _ (R.sub hi hb),R.val hj ha,R.val hi hb,
    R.tripleValue hi hu hw] at hv
  rw [R.tripleMiddle hm hi ha] at he hv
  have hb' : R.tripleWidth i * (w-b) = R.tripleRight i := by
    unfold tripleWidth tripleRight
    linarith [congrArg (R.slope i * ·) he]
  constructor
  · have hp : 0 < w-b := pos_of_mul_pos_right (hb'.symm ▸ R.tripleRight_pos hi)
      (R.tripleWidth_pos hi).le
    exact (R.low_le hi hb).trans_lt (sub_pos.mp hp)
  · unfold tripleWidth tripleLeft
    linarith [congrArg (R.slope (i+2) * ·) he]

theorem tripleAxis (hm : ∀ i, 0 < i → i < n → (R.row i).card = 1)
    (hi : i+2 ≤ n) (hu : u ∈ R.row i) (hw : w ∈ R.row (i+2))
    (hg : u+w ∈ R.axis (i+1)) :
    (u+w = R.low (i+1) ∧ R.tripleWidth i * u = R.tripleLeft i ∧
      R.tripleWidth i * w = R.tripleRight i) ∨
    (u+w = 2 * R.low (i+1) ∧ R.tripleWidth i * u = 2 * R.tripleLeft i ∧
      R.tripleWidth i * w = 2 * R.tripleRight i) := by
  have hv := (R.axis_spec (by omega : i+1 ≤ n) hg).2
  rw [R.tripleValue hi hu hw] at hv
  rcases mem_union.mp hg with h|h
  · have he := R.tripleMiddle hm hi h
    refine Or.inl ⟨he,?_,?_⟩
    · unfold tripleWidth tripleLeft
      rw [← he]
      linarith
    · unfold tripleWidth tripleRight
      rw [← he]
      linarith
  · obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp h
    rw [R.tripleMiddle hm hi ha,R.tripleMiddle hm hi hb,← two_mul] at he
    refine Or.inr ⟨he.symm,?_,?_⟩
    · unfold tripleWidth tripleLeft
      linarith [congrArg (R.slope (i+2) * ·) he,congrArg (R.slope (i+1) * ·) he]
    · unfold tripleWidth tripleRight
      linarith [congrArg (R.slope i * ·) he,congrArg (R.slope (i+1) * ·) he]

end Early.SumProduct.Fan.Rows
end
