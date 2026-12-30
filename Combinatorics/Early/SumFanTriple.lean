import Early.SumFanTripleBounds

/-! # The local recurrence and the three-ray case

When the two least outer points sum to twice the middle point,
every outer pair has the same two coordinates. Both outer rows
are then singletons. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Fan.Rows
variable {B : Finset ℝ} {v : ℝ → ℝ} {n : ℕ} (R : Rows v B n)
variable {i : ℕ} {u w : ℝ}

theorem triple (hs : ∀ i, i+2 ≤ n → ∀ x ∈ R.row i, ∀ z ∈ R.row (i+2),
      x+z ∈ R.gap i ∪ R.axis (i+1) ∪ R.gap (i+1))
    (hm : ∀ i, 0 < i → i < n → (R.row i).card = 1)
    (i : ℕ) (hi : i+2 ≤ n) :
    R.low i + R.low (i+2) = R.low (i+1) ∨
    (R.low i + R.low (i+2) = 2 * R.low (i+1) ∧
      (R.row i).card = 1 ∧ (R.row (i+2)).card = 1) := by
  rcases R.tripleLows hs hm hi with h|⟨h,hl,hr⟩
  · exact Or.inl h
  have hi' : i ≤ n := by omega
  have ht := R.tripleWidth_pos hi
  have hp (u) (hu : u ∈ R.row i) (w) (hw : w ∈ R.row (i+2)) :
      R.tripleWidth i * u = 2 * R.tripleLeft i ∧
      R.tripleWidth i * w = 2 * R.tripleRight i := by
    rcases R.triplePair hs hm hi hu hw with h|h|h
    · linarith [R.tripleLeft_pos hi,mul_le_mul_of_nonneg_left (R.low_le hi' hu) ht.le]
    · linarith [R.tripleRight_pos hi,mul_le_mul_of_nonneg_left (R.low_le hi hw) ht.le]
    · exact h
  refine Or.inr ⟨h,?_,?_⟩
  · exact tripleSingle (R.full i hi') ht
      (fun u hu => (hp u hu _ (R.low_mem hi)).1)
  · exact tripleSingle (R.full (i+2) hi) ht
      (fun w hw => (hp _ (R.low_mem hi') w hw).2)

theorem ends_two (hs : ∀ i, i+2 ≤ n → ∀ x ∈ R.row i, ∀ z ∈ R.row (i+2),
      x+z ∈ R.gap i ∪ R.axis (i+1) ∪ R.gap (i+1))
    (hm : ∀ i, 0 < i → i < n → (R.row i).card = 1)
    (hn : n = 2) (ht : 6 ≤ (R.row 0).card + (R.row 1).card + (R.row 2).card) :
    (R.row 0).card = 1 ∨ (R.row 2).card = 1 := by
  by_cases hl : (R.row 0).card = 1
  · exact Or.inl hl
  by_cases hr : (R.row 2).card = 1
  · exact Or.inr hr
  obtain ⟨ha,hb⟩ := R.tripleBounds hs hm (by omega : 0+2 ≤ n) hl hr
  change (R.row 2).card ≤ 2 at hb
  have hc := hm 1 (by omega) (by omega)
  omega

end Early.SumProduct.Fan.Rows
end
