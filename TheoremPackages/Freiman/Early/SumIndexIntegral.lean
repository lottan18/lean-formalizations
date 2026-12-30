import Early.SumIndexPlanar

/-! Taking the planar conclusion back to natural numbers. Both
initial terms are integers, and at least one progression contains
two consecutive terms, so the step is integral too. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct
namespace Index

def segment (x d n : ℕ) : Finset ℕ := (range n).image (fun i => x+i*d)

def TwoSegments (A : Finset ℕ) : Prop :=
  ∃ x y d m n : ℕ, 0 < d ∧ 0 < m ∧ 0 < n ∧
    Disjoint (segment x d m) (segment y d n) ∧ A = segment x d m ∪ segment y d n

variable {A : Finset ℕ}

theorem segment_real (x d n : ℕ) : realSet (segment x d n) = seg x d n := by
  rw [realSet,segment,image_image,seg]
  apply image_congr
  intro i _
  simp

theorem step_nat {x n : ℕ} {d : ℝ} (hd : 0 < d)
    (hn : 1 < n) (hs : seg x d n ⊆ realSet A) :
    ∃ r : ℕ, (r:ℝ) = d := by
  have hx : (x:ℝ)+d ∈ realSet A := hs (mem_image.mpr ⟨1,mem_range.mpr hn,by simp⟩)
  obtain ⟨y,_,hy⟩ := mem_image.mp hx
  have hxy : (x:ℝ) ≤ y := by rw [hy]; exact le_add_of_nonneg_right hd.le
  refine ⟨y-x,?_⟩
  rw [Nat.cast_sub (by exact_mod_cast hxy : x ≤ y),hy,add_sub_cancel_left]

theorem two_segments (hk : 3 ≤ A.card) (ht : TwoAP (realSet A)) : TwoSegments A := by
  obtain ⟨x,y,d,hd,m,n,hm,hn,hj,he⟩ := ht
  have hL : seg x d m ⊆ realSet A := by rw [he]; exact subset_union_left
  have hR : seg y d n ⊆ realSet A := by rw [he]; exact subset_union_right
  obtain ⟨a,_,rfl⟩ := mem_image.mp (hL (show x ∈ seg x d m from
    mem_image.mpr ⟨0,mem_range.mpr hm,by simp⟩))
  obtain ⟨b,_,rfl⟩ := mem_image.mp (hR (show y ∈ seg y d n from
    mem_image.mpr ⟨0,mem_range.mpr hn,by simp⟩))
  have hs : 3 ≤ m + n := by
    rw [← real_card A,he,card_union_of_disjoint hj] at hk
    exact hk.trans (Nat.add_le_add (card_image_le.trans_eq (card_range m))
      (card_image_le.trans_eq (card_range n)))
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, (r:ℝ) = d := by
    by_cases hm' : 1 < m
    · exact step_nat hd hm' hL
    exact step_nat hd (by omega : 1 < n) hR
  refine ⟨a,b,r,m,n,Nat.cast_pos.mp hd,hm,hn,?_,?_⟩
  · rw [← segment_real,← segment_real] at hj
    exact (disjoint_image (Nat.cast_injective (R:=ℝ))).mp hj
  · rw [← segment_real,← segment_real] at he
    unfold realSet at he
    rw [← image_union] at he
    exact image_injective Nat.cast_injective he

end Index
end Early.SumProduct
end
