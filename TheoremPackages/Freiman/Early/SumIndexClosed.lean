import Early.SumIndexEquality

/-! The occupied classes other than the smallest one form a
subgroup. If their sumset contained that last class, all but at most
two sums would already belong to the original set of classes. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Index
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U S X Y : Finset G}

theorem group_of_closed (hz : 0 ∈ U) (ha : U + U ⊆ U) : GroupSet U := by
  refine ⟨hz,fun x y => ha (mem_add.mpr ⟨_,x,_,y,rfl⟩),?_⟩
  intro a ha'
  have hs : {a}+U ⊆ U := (add_subset_add (singleton_subset_iff.mpr ha') Subset.rfl).trans ha
  have he := eq_of_subset_of_card_le hs (card_singleton_add _ _).ge
  obtain ⟨x,hx,y,hy,hxy⟩ := mem_add.mp (show 0 ∈ {a}+U by rwa [he])
  rw [mem_singleton.mp hx] at hxy
  rwa [← eq_neg_of_add_eq_zero_right hxy]

variable {R : Finset G} {a t : G → ℕ} {h : ℕ} {s c : G}
namespace Tiling
variable (T : Tiling R a t h) (P : Split R a s c)
include T P

theorem almost (hq : 3 ≤ R.card) : R.erase s + R.erase s ⊆ R := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  obtain ⟨hx',hx₁⟩ := mem_erase.mp hx
  obtain ⟨hy',hy₁⟩ := mem_erase.mp hy
  by_cases h₀ : x=0
  · rwa [h₀,zero_add]
  by_cases h₁ : y=0
  · rwa [h₁,add_zero]
  exact (T.large_sum P hq (mem_erase.mpr ⟨hx',mem_erase.mpr ⟨h₀,hx₁⟩⟩)
    (mem_erase.mpr ⟨hy',mem_erase.mpr ⟨h₁,hy₁⟩⟩)).1

theorem three (hq : 3 ≤ R.card) (hs : s ∈ R.erase s + R.erase s) :
    R.card ≤ 3 := by
  obtain ⟨x,hx,y,hy,he⟩ := mem_add.mp hs
  have hpair {u v : G} (hu : u ∈ R.erase s) (hv : v ∈ R.erase s) :=
    T.almost P hq (mem_add.mpr ⟨u,hu,v,hv,rfl⟩)
  have hsub : R+R ⊆ insert (s+s) (insert (s+x) R) := by
    have hspecial (z : G) (hz : z ∈ R) : s+z ∈ insert (s+s) (insert (s+x) R) := by
      by_cases hs : z=s
      · rw [hs]; exact mem_insert_self _ _
      apply mem_insert_of_mem
      by_cases hx' : z=x
      · rw [hx']; exact mem_insert_self _ _
      have hyz := hpair hy (mem_erase.mpr ⟨hs,hz⟩)
      have hn : y+z ≠ s := by
        rw [← he,add_comm x]
        exact mt add_left_cancel hx'
      rw [← he,add_assoc x y z]
      exact mem_insert_of_mem (hpair hx (mem_erase.mpr ⟨hn,hyz⟩))
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
    by_cases hu' : u=s
    · rw [hu']; exact hspecial _ hv
    by_cases hv' : v=s
    · rw [hv',add_comm u s]; exact hspecial _ hu
    exact mem_insert_of_mem (mem_insert_of_mem
      (hpair (mem_erase.mpr ⟨hu',hu⟩) (mem_erase.mpr ⟨hv',hv⟩)))
  have := card_le_card hsub
  have := card_insert_le (s+s) (insert (s+x) R)
  have := card_insert_le (s+x) R
  have := T.space
  omega

theorem subgroup : GroupSet (R.erase s) := by
  have hz : 0 ∈ R.erase s := mem_erase.mpr ⟨P.sne.symm,T.zero⟩
  apply group_of_closed hz
  intro z hz'
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz'
  by_cases hx0 : x = 0
  · rwa [hx0,zero_add]
  by_cases hy0 : y = 0
  · rwa [hy0,add_zero]
  have hq : 3 ≤ R.card := by
    have hh : 1 < (R.erase s).card := one_lt_card.mpr ⟨x,hx,0,hz,hx0⟩
    have := card_erase_add_one P.smem
    omega
  have hm := T.large_sum P hq
    (mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_erase.mpr ⟨hx0,(mem_erase.mp hx).2⟩⟩)
    (mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_erase.mpr ⟨hy0,(mem_erase.mp hy).2⟩⟩)
  refine mem_erase.mpr ⟨fun he => ?_,hm.1⟩
  have := hm.2 he
  have := T.three P hq (mem_add.mpr ⟨_,hx,_,hy,he⟩)
  have := T.inner_card P
  have := T.inner_sum P a
  have := T.max₀
  have := T.singleton P hq
  have := T.size
  have hl : (∑ x ∈ inner R s, a x) ≤ (inner R s).card * 2 := by
    simpa using sum_le_sum (s:=inner R s) (f:=a) (g:=fun _ => 2)
      (fun x hx => le_trans (T.inner_le x hx) (hm.2 he))
  omega

end Tiling
end Early.SumProduct.Index
end
