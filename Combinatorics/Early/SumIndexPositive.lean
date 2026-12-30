import Early.SumIndexIntegral

/-! Freiman’s 3k−3 theorem on positive integers. The diameter
estimate gives 2k−1 terms, which also gives the 2k+1 version of
Theorem 3.1 in arXiv:2307.06874. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct
namespace Index
variable {A : Finset ℕ}

theorem segment_affine (c e x d n : ℕ) :
    (segment x d n).image (fun i => c+i*e) = segment (c+x*e) (d*e) n := by
  rw [segment,image_image,segment]
  apply image_congr
  intro i _
  simp [add_mul,mul_assoc,add_assoc]

theorem TwoSegments.affine {c e : ℕ} (he : 0 < e) (ht : TwoSegments A) :
    TwoSegments (A.image (fun i => c+i*e)) := by
  obtain ⟨x,y,d,m,n,hd,hm,hn,hj,h⟩ := ht
  refine ⟨c+x*e,c+y*e,d*e,m,n,mul_pos hd he,hm,hn,?_,?_⟩
  · have hi : Function.Injective (fun i : ℕ => c+i*e) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_right he (Nat.add_left_cancel h)
    rw [← segment_affine,← segment_affine]
    exact (disjoint_image hi).mpr hj
  rw [h,image_union,segment_affine,segment_affine]

theorem positive_three (hp : ∀ a ∈ A, 0 < a) (hk : 7 ≤ A.card)
    (hs : (A+A).card ≤ 3*A.card-3) :
    (∃ x d : ℕ, 0 < d ∧ A ⊆ segment x d (2*A.card-1)) ∨ TwoSegments A := by
  obtain ⟨x,d,M,B,_,hd,_,hz,hu,hb,hg,hc,hc',he⟩ :=
    Freiman.normalize hp (by omega)
  by_cases hl : 2*B.card ≤ M+1
  · have ht := two_segments (A:=B) (by omega)
      (normalized_two hz hu hb hg (by omega) hl (by omega))
    right
    rw [he]
    exact ht.affine hd
  refine Or.inl ⟨x,d,hd,?_⟩
  intro z h
  rw [he] at h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have := hb _ hi
  exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩

end Index
end Early.SumProduct
end
