import Early.SumFanTight

/-! # Equality on one ray

Adding the least point to any point other than the largest stays
on the row. Thus translation by the least point identifies the row
without its last term with the row without its first term. Summing
gives the last term and hence the length of the progression. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Fan.Rows
variable {B : Finset ℝ} {v : ℝ → ℝ} {n : ℕ} (R : Rows v B n) {i : ℕ}

theorem segment_step (hn : 1 ≤ n) (hs : tight B) (hi : i ≤ n)
    {u : ℝ} (hu : u ∈ R.row i) (hne : u ≠ R.high i) : u + R.low i ∈ R.row i := by
  have ht : u + R.low i ∈ R.axis i :=
    mem_union_right _ (mem_add.mpr ⟨u,hu,_,R.low_mem hi,rfl⟩)
  rw [← R.closed hn hs hi] at ht
  rcases mem_union.mp ht with h|h
  · exact h
  obtain ⟨z,hz,he⟩ := mem_image.mp h
  have hg := lt_of_le_of_ne (R.le_high hi hu) hne
  exact (ne_of_lt (add_lt_add_of_lt_of_le hg (R.low_le hi hz)) he.symm).elim

theorem segment_translate (hn : 1 ≤ n) (hs : tight B) (hi : i ≤ n) :
    ((R.row i).erase (R.high i)).image (· + R.low i) = (R.row i).erase (R.low i) := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    exact mem_erase.mpr ⟨(lt_add_of_pos_left _ (R.positive hi hu)).ne',
      R.segment_step hn hs hi hu hne⟩
  · rw [card_image_of_injective _ (add_left_injective _),
      card_erase_of_mem (R.low_mem hi),card_erase_of_mem (R.high_mem hi)]

theorem segment_high (hn : 1 ≤ n) (hs : tight B) (hi : i ≤ n) :
    R.high i = ((R.row i).card : ℝ) * R.low i := by
  have h := congrArg (fun S : Finset ℝ => ∑ x ∈ S, x) (R.segment_translate hn hs hi)
  rw [sum_image (add_left_injective _).injOn,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_erase_of_mem (R.high_mem hi),Nat.cast_sub (card_pos.mpr (R.full i hi)),Nat.cast_one] at h
  have ha := sum_erase_add _ (fun x : ℝ => x) (R.high_mem hi)
  have hb := sum_erase_add _ (fun x : ℝ => x) (R.low_mem hi)
  linarith

theorem segment (hn : 1 ≤ n) (hs : tight B) (hi : i ≤ n) :
    R.row i = seg (R.low i) (R.low i) (R.row i).card := by
  have hp := R.positive hi (R.low_mem hi)
  have ha (j : ℕ) (hj : j < (R.row i).card) : R.low i + j * R.low i ∈ R.row i := by
    induction j with
    | zero => simpa using R.low_mem hi
    | succ j ih =>
      have hj' : (j:ℝ)+1 < ((R.row i).card : ℝ) := by exact_mod_cast hj
      have hx : R.low i + j * R.low i < R.high i := by
        rw [R.segment_high hn hs hi]
        linarith [mul_lt_mul_of_pos_right hj' hp]
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact R.segment_step hn hs hi (ih (by omega)) hx.ne
  have hin : Function.Injective (fun j : ℕ => R.low i + j * R.low i) := by
    intro a b he
    have ht : (a:ℝ) = b := mul_right_cancel₀ hp.ne' (add_left_cancel he)
    exact_mod_cast ht
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact ha _ (mem_range.mp hj)
  · rw [seg,card_image_of_injective _ hin,card_range]

end Early.SumProduct.Fan.Rows
end
