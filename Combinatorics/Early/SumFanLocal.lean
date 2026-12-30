import Early.SumFanTight

/-! In an extremal fan the sum of points two rays apart lies in one
of the two intervening open cones or on the ray separating them. -/
open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Fan
namespace Rows
variable {B : Finset ℝ} {v : ℝ → ℝ} {n : ℕ} (R : Rows v B n)
variable {i j : ℕ} {x y : ℝ}

theorem locality (hs : tight B) (i : ℕ) (hi : i+2 ≤ n)
    (x : ℝ) (hx : x ∈ R.row i) (z : ℝ) (hz : z ∈ R.row (i+2)) :
    x+z ∈ R.gap i ∪ R.axis (i+1) ∪ R.gap (i+1) := by
  have h₀ : i ≤ n := by omega
  have h₁ : i+1 ≤ n := by omega
  have hxp := R.positive h₀ hx
  have hzp := R.positive hi hz
  have hp := add_pos hxp hzp
  have ha := R.lt (by omega : i < i+2) hi
  have hlow : R.slope i * (x+z) < v (x+z) := by
    rw [R.add _ (R.sub h₀ hx) _ (R.sub hi hz),R.val h₀ hx,R.val hi hz,mul_add]
    exact add_lt_add_right (mul_lt_mul_of_pos_right ha hzp) _
  have hupp : v (x+z) < R.slope (i+2) * (x+z) := by
    rw [R.add _ (R.sub h₀ hx) _ (R.sub hi hz),R.val h₀ hx,R.val hi hz,mul_add]
    exact add_lt_add_left (mul_lt_mul_of_pos_right ha hxp) _
  have hsum : x+z ∈ R.fan := by
    rw [(R.sat (by omega) hs).1]
    exact mem_add.mpr ⟨_,mem_insert_of_mem (R.sub h₀ hx),_,
      mem_insert_of_mem (R.sub hi hz),rfl⟩
  have hmon {s t : ℕ} (hst : s ≤ t) (ht : t ≤ n) :
      R.slope s * (x+z) ≤ R.slope t * (x+z) :=
    mul_le_mul_of_nonneg_right (R.strict.monotoneOn (hst.trans ht) ht hst) hp.le
  rcases mem_insert.mp hsum with h|h
  · exact (hp.ne' h).elim
  rcases mem_union.mp h with h|h
  · obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp h
    have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
    have he := (R.axis_spec hjn hj').2
    have h₁ : i < j := lt_of_not_ge fun h => hlow.not_ge (he.trans_le (hmon h h₀))
    have h₂ : j < i+2 := lt_of_not_ge fun h => hupp.not_ge ((hmon h hjn).trans_eq he.symm)
    have : j = i+1 := by omega
    subst j
    exact mem_union_left _ (mem_union_right _ hj')
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp h
  have hjn := mem_range.mp hj
  obtain ⟨_,hl,hu⟩ := R.gap_spec hjn hj'
  have h₁ : i < j+1 := lt_of_not_ge fun h => (hlow.trans hu).not_ge (hmon h h₀)
  have h₂ : j < i+2 := lt_of_not_ge fun h => (hl.trans hupp).not_ge (hmon h hjn.le)
  rcases show j = i ∨ j = i+1 by omega with rfl|rfl
  · exact mem_union_left _ (mem_union_left _ hj')
  · exact mem_union_right _ hj'

end Rows
end Early.SumProduct.Fan
end
