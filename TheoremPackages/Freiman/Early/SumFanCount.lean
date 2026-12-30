import Early.SumFanPieces

/-! Disjointness and sizes of the pieces in the fan. -/
open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Fan
namespace Rows
variable {B : Finset ℝ} {v : ℝ → ℝ} {n : ℕ} (R : Rows v B n)
variable {i j : ℕ} {x y : ℝ}

theorem separate (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) :
    Disjoint (R.axis i) (R.axis j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hp,he⟩ := R.axis_spec hi hx
  have h := mul_right_cancel₀ hp.ne' (he.symm.trans (R.axis_spec hj hy).2)
  exact hij (R.strict.injOn hi hj h)

theorem row_disjoint (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) :
    Disjoint (R.row i) (R.row j) :=
  (R.separate hi hj hij).mono subset_union_left subset_union_left

theorem split (hi : i ≤ n) (hj : j < n) : Disjoint (R.axis i) (R.gap j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hp,he⟩ := R.axis_spec hi hx
  obtain ⟨_,hl,hu⟩ := R.gap_spec hj hy
  rw [he] at hl hu
  have h₁ := (mul_lt_mul_iff_left₀ hp).mp hl
  have h₂ := (mul_lt_mul_iff_left₀ hp).mp hu
  rcases le_or_gt i j with h|h
  · exact h₁.not_ge (R.strict.monotoneOn hi hj.le h)
  · exact h₂.not_ge (R.strict.monotoneOn hj hi (show j+1 ≤ i from h))

theorem distinct (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    Disjoint (R.gap i) (R.gap j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hp,hl,hu⟩ := R.gap_spec hi hx
  obtain ⟨_,hl',hu'⟩ := R.gap_spec hj hy
  rcases lt_or_gt_of_ne hij with h|h
  · exact (hl'.trans hu).not_ge (mul_le_mul_of_nonneg_right
      (R.strict.monotoneOn hi hj.le (show i+1 ≤ j from h)) hp.le)
  · exact (hl.trans hu').not_ge (mul_le_mul_of_nonneg_right
      (R.strict.monotoneOn hj hi.le (show j+1 ≤ i from h)) hp.le)

theorem card_rows : B.card = ∑ i ∈ range (n+1), (R.row i).card := by
  have he : B = (range (n+1)).biUnion R.row := by
    ext x
    rw [mem_biUnion]
    constructor
    · intro hx
      obtain ⟨i,hi,hx⟩ := R.cover x hx
      exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),hx⟩
    · rintro ⟨i,hi,hx⟩
      exact R.sub (Nat.le_of_lt_succ (mem_range.mp hi)) hx
  conv_lhs => rw [he]
  apply card_biUnion
  intro i hi j hj hij
  exact R.row_disjoint (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj)) hij

theorem card_axes : R.axes.card = ∑ i ∈ range (n+1), (R.axis i).card := by
  apply card_biUnion
  intro i hi j hj hij
  exact R.separate (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj)) hij

theorem card_gaps : R.gaps.card = ∑ i ∈ range n, (R.row i).card * (R.row (i+1)).card := by
  rw [gaps,card_biUnion]
  · exact sum_congr rfl fun _ hi => R.card_gap (mem_range.mp hi)
  intro i hi j hj hij
  exact R.distinct (mem_range.mp hi) (mem_range.mp hj) hij

def fan := insert (0:ℝ) (R.axes ∪ R.gaps)

theorem card_fan : R.fan.card = R.axes.card + R.gaps.card + 1 := by
  have hd : Disjoint R.axes R.gaps := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (R.split (Nat.le_of_lt_succ (mem_range.mp hi)) (mem_range.mp hj)) hx hy
  have h0 : (0:ℝ) ∉ R.axes ∪ R.gaps := by
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h
      exact lt_irrefl _ (R.axis_spec (Nat.le_of_lt_succ (mem_range.mp hi)) hx).1
    obtain ⟨j,hj,hy⟩ := mem_biUnion.mp h
    exact lt_irrefl _ (R.gap_spec (mem_range.mp hj) hy).1
  rw [fan,card_insert_of_notMem h0,card_union_of_disjoint hd]

theorem contained : R.fan ⊆ insert 0 B + insert 0 B := by
  intro x hx
  have hz : (0:ℝ) ∈ insert 0 B := mem_insert_self .. 
  have h (i : ℕ) (hi : i ≤ n) : R.row i ⊆ insert 0 B := (R.sub hi).trans (subset_insert ..)
  rcases mem_insert.mp hx with rfl|hx
  · exact mem_add.mpr ⟨_,hz,_,hz,zero_add _⟩
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    have hu := h i (Nat.le_of_lt_succ (mem_range.mp hi))
    rcases mem_union.mp hx with hx|hx
    · exact mem_add.mpr ⟨_,hz,_,hu hx,zero_add _⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    exact mem_add.mpr ⟨_,hu ha,_,hu hb,rfl⟩
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
  have ht := mem_range.mp hi
  exact mem_add.mpr ⟨_,h i ht.le ha,_,h (i+1) ht hb,rfl⟩

end Rows
end Early.SumProduct.Fan
end
