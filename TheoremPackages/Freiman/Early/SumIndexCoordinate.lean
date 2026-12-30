import Early.SumIndexClosed

/-! An auxiliary coordinate for the planar equality argument.
On the quotient by a critical subgroup this coordinate distinguishes
the lone exceptional class from the remaining classes. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Index
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U S X Y : Finset G}

def Coordinate (S : Finset G) : Prop :=
  ∃ w : G → ℝ, w 0 = 0 ∧ (∃ x ∈ S, w x ≠ 0) ∧
    ∀ x ∈ S, ∀ y ∈ S, w (x+y) = w x + w y

theorem Tiling.coordinate {R : Finset G} {a t : G → ℕ} {h : ℕ}
    (T : Tiling R a t h) (hr : 2 ≤ R.card) : Coordinate R := by
  obtain ⟨s,c,P⟩ := T.split hr
  let U := R.erase s
  have hu : GroupSet U := T.subgroup P
  have hs : s ∉ U := notMem_erase _ _
  have hd : s+s ∉ U := by
    intro hn
    have hsub : R+R ⊆ U ∪ ({s}+U) := by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
      by_cases he : x=s
      · rw [he]
        by_cases he' : y=s
        · rw [he']; exact mem_union_left _ hn
        exact mem_union_right _ (mem_add.mpr
          ⟨_,mem_singleton_self _,_,mem_erase.mpr ⟨he',hy⟩,rfl⟩)
      by_cases he' : y=s
      · rw [he',add_comm x s]
        exact mem_union_right _ (mem_add.mpr
          ⟨_,mem_singleton_self _,_,mem_erase.mpr ⟨he,hx⟩,rfl⟩)
      exact mem_union_left _ (hu.add (mem_erase.mpr ⟨he,hx⟩) (mem_erase.mpr ⟨he',hy⟩))
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton_add] at this
    have : U.card + 1 = R.card := card_erase_add_one P.smem
    have := T.space
    omega
  let w (x : G) : ℝ := if x ∈ U then 0 else if x = s+s then 2 else 1
  have hw (x) (hx : x ∈ U) : w x = 0 := if_pos hx
  have hsum (x) (hx : x ∈ U) : w (s+x) = 1 := by
    have hn : s+x ∉ U := fun h => hs (by simpa using hu.add h (hu.neg hx))
    have he : s+x ≠ s+s := fun e => hs (add_left_cancel e ▸ hx)
    simp [w,hn,he]
  have h1 : w s = 1 := by simpa using hsum _ hu.zero
  refine ⟨w,hw _ hu.zero,⟨s,P.smem,by rw [h1]; exact one_ne_zero⟩,?_⟩
  intro x hx y hy
  by_cases h : x=s
  · rw [h,h1]
    by_cases h' : y=s
    · rw [h',h1]
      simp [w,hd,one_add_one_eq_two]
    have hy' : y ∈ U := mem_erase.mpr ⟨h',hy⟩
    rw [hsum _ hy',hw _ hy',add_zero]
  have hx' : x ∈ U := mem_erase.mpr ⟨h,hx⟩
  by_cases h' : y=s
  · rw [h',h1,add_comm x s,hsum _ hx',hw _ hx',zero_add]
  have hy' : y ∈ U := mem_erase.mpr ⟨h',hy⟩
  rw [hw _ (hu.add hx' hy'),hw _ hx',hw _ hy',zero_add]

omit [DecidableEq G] in
theorem Coordinate.pull {Q : Type} [AddCommGroup Q] [DecidableEq Q] (f : G →+ Q)
    (h : Coordinate (S.image f)) : Coordinate S := by
  obtain ⟨w,h0,⟨z,hz,hn⟩,ha⟩ := h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨fun a => w (f a),by simpa using h0,⟨x,hx,hn⟩,
    fun a ha' b hb' => by
      simp only [map_add]; exact ha _ (mem_image_of_mem _ ha') _ (mem_image_of_mem _ hb')⟩

end Early.SumProduct.Index
end
