import Early.SumFanTripleCoordinates

/-! # The allowable pairs on two outer rays

If neither outer coordinate is the corresponding coordinate of
the middle point, the sum must be twice that point. Consequently
two nonsingleton outer rows can each have at most two elements. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Fan.Rows
variable {B : Finset ℝ} {v : ℝ → ℝ} {n : ℕ} (R : Rows v B n)
variable {i : ℕ} {u w : ℝ}

theorem triplePair (hs : ∀ i, i+2 ≤ n → ∀ x ∈ R.row i, ∀ z ∈ R.row (i+2),
      x+z ∈ R.gap i ∪ R.axis (i+1) ∪ R.gap (i+1))
    (hm : ∀ i, 0 < i → i < n → (R.row i).card = 1)
    (hi : i+2 ≤ n) (hu : u ∈ R.row i) (hw : w ∈ R.row (i+2)) :
    R.tripleWidth i * u = R.tripleLeft i ∨
    R.tripleWidth i * w = R.tripleRight i ∨
    (R.tripleWidth i * u = 2 * R.tripleLeft i ∧
      R.tripleWidth i * w = 2 * R.tripleRight i) := by
  rcases mem_union.mp (hs i hi u hu w hw) with h|h
  · rcases mem_union.mp h with h|h
    · exact Or.inr (Or.inl (R.tripleGapLeft hm hi hu hw h).2)
    · rcases R.tripleAxis hm hi hu hw h with h|h
      · exact Or.inl h.2.1
      · exact Or.inr (Or.inr h.2)
  · exact Or.inl (R.tripleGapRight hm hi hu hw h).2

theorem tripleLows (hs : ∀ i, i+2 ≤ n → ∀ x ∈ R.row i, ∀ z ∈ R.row (i+2),
      x+z ∈ R.gap i ∪ R.axis (i+1) ∪ R.gap (i+1))
    (hm : ∀ i, 0 < i → i < n → (R.row i).card = 1)
    (hi : i+2 ≤ n) :
    R.low i + R.low (i+2) = R.low (i+1) ∨
    (R.low i + R.low (i+2) = 2 * R.low (i+1) ∧
      R.tripleWidth i * R.low i = 2 * R.tripleLeft i ∧
      R.tripleWidth i * R.low (i+2) = 2 * R.tripleRight i) := by
  have hl := R.low_mem (by omega : i ≤ n)
  have hr := R.low_mem hi
  rcases mem_union.mp (hs i hi _ hl _ hr) with h|h
  · rcases mem_union.mp h with h|h
    · exact (lt_irrefl _ (R.tripleGapLeft hm hi hl hr h).1).elim
    · exact (R.tripleAxis hm hi hl hr h).imp And.left id
  · exact (lt_irrefl _ (R.tripleGapRight hm hi hl hr h).1).elim

theorem tripleSingle {X : Finset ℝ} (hX : X.Nonempty) {a b : ℝ} (ha : 0 < a)
    (h : ∀ x ∈ X, a*x = b) : X.card = 1 := by
  apply le_antisymm _ (card_pos.mpr hX)
  exact card_le_one.mpr fun x hx y hy => mul_left_cancel₀ ha.ne' ((h x hx).trans (h y hy).symm)

theorem tripleMiss {X : Finset ℝ} (hX : X.Nonempty) {a : ℝ} (ha : 0 < a)
    (h : X.card ≠ 1) (b : ℝ) : ∃ x ∈ X, a*x ≠ b := by
  by_contra hn
  exact h (tripleSingle hX ha (b := b) fun x hx => by_contra fun he => hn ⟨x,hx,he⟩)

theorem tripleTwo {X : Finset ℝ} {a b : ℝ} (ha : 0 < a)
    (h : ∀ x ∈ X, a*x = b ∨ a*x = 2*b) : X.card ≤ 2 := by
  have hi : Function.Injective (a * ·) := fun _ _ => mul_left_cancel₀ ha.ne'
  have hs : X.image (a * ·) ⊆ {b,2*b} := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_insert.mpr ((h _ hx).imp id mem_singleton.mpr)
  rw [← card_image_of_injective X hi]
  apply (card_le_card hs).trans
  exact (card_insert_le _ _).trans (by simp)

theorem tripleBounds (hs : ∀ i, i+2 ≤ n → ∀ x ∈ R.row i, ∀ z ∈ R.row (i+2),
      x+z ∈ R.gap i ∪ R.axis (i+1) ∪ R.gap (i+1))
    (hm : ∀ i, 0 < i → i < n → (R.row i).card = 1)
    (hi : i+2 ≤ n) (hl : (R.row i).card ≠ 1) (hr : (R.row (i+2)).card ≠ 1) :
    (R.row i).card ≤ 2 ∧ (R.row (i+2)).card ≤ 2 := by
  have ht := R.tripleWidth_pos hi
  obtain ⟨u,hu,hu'⟩ := tripleMiss (R.full i (by omega)) ht hl (R.tripleLeft i)
  obtain ⟨w,hw,hw'⟩ := tripleMiss (R.full (i+2) hi) ht hr (R.tripleRight i)
  constructor
  · apply tripleTwo ht (b := R.tripleLeft i)
    intro x hx
    rcases R.triplePair hs hm hi hx hw with h|h|h
    · exact Or.inl h
    · exact (hw' h).elim
    · exact Or.inr h.1
  · apply tripleTwo ht (b := R.tripleRight i)
    intro z hz
    rcases R.triplePair hs hm hi hu hz with h|h|h
    · exact (hu' h).elim
    · exact Or.inl h
    · exact Or.inr h.2

end Early.SumProduct.Fan.Rows
end
