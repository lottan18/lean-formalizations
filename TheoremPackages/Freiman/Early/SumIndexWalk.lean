import Early.SumIndexCoordinate

/-! A generating step with one new residue gives an interval in
cyclic coordinates. Its double is shorter than the modulus, so these
coordinates linearize the sums. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Index
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U S X Y : Finset G}

theorem exit [Fintype G] {d : G} (hd : Spans {0,d} univ)
    (hne : S.Nonempty) (hp : S ≠ univ) : ∃ x ∈ S, d+x ∉ S := by
  by_contra! h
  have hs : ({0,d} : Finset G)+S ⊆ S := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    rcases mem_insert.mp ha with he|he
    · rwa [he,zero_add]
    rw [mem_singleton.mp he]
    exact h _ hb
  obtain ⟨x,hx⟩ := hne
  apply hp
  exact eq_univ_of_forall fun y => hd.invariant hs
    (mem_add.mpr ⟨y-x,mem_univ _,_,hx,sub_add_cancel _ _⟩)

theorem walk [Fintype G] {d a : G} (hd : Spans {0,d} univ)
    (hp : S ≠ univ) (ha : a ∈ S) (hn : d+a ∉ S)
    (hg : (S ∪ ({d}+S)).card ≤ S.card+1)
    (f : G → ℕ) (hz : f a = 0) (hs : ∀ x, f x ≤ f (d+x) + 1) :
    ∀ x ∈ S, f x < S.card := by
  have hsmall : ((S ∪ ({d}+S)) \ S).card ≤ 1 := by
    rw [card_sdiff_of_subset subset_union_left]
    omega
  have hout (x) (hx : x ∈ S) (hn : d+x ∉ S) : d+x ∈ (S ∪ ({d}+S)) \ S :=
    mem_sdiff.mpr ⟨mem_union_right _ (mem_add.mpr ⟨_,mem_singleton_self _,_,hx,rfl⟩),hn⟩
  let W (n : ℕ) := S.filter (fun x => n ≤ f x)
  have hW (n : ℕ) (h : (W n).Nonempty) : n + (W n).card ≤ S.card := by
    induction n with
    | zero => exact (zero_add _).trans_le (card_le_card (filter_subset _ _))
    | succ n ih =>
      have hsub : W (n+1) ⊆ W n := by
        intro x hx
        obtain ⟨hx,hf⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,Nat.le_of_succ_le hf⟩
      have hne := h.mono hsub
      obtain ⟨x,hx,hx'⟩ := exit hd hne (fun he => hp
        (Subset.antisymm (subset_univ _) (he ▸ (show W n ⊆ S from filter_subset _ _))))
      have hn' : x ∉ W (n+1) := by
        intro hm
        obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hm
        by_cases hs' : d+x ∈ S
        · exact hx' (mem_filter.mpr ⟨hs',by have := hs x; omega⟩)
        have he : x=a := add_left_cancel (card_le_one.mp hsmall _ (hout x hx₁ hs') _ (hout a ha hn))
        rw [he,hz] at hx₂
        omega
      have := card_lt_card (ssubset_of_subset_of_ne hsub (fun he => hn' (he.symm ▸ hx)))
      have := ih hne
      omega
  intro x hx
  have hm : (W (f x)).Nonempty := ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩
  have := hW _ hm
  have := card_pos.mpr hm
  omega

variable {M : ℕ} [NeZero M]

theorem multiplier {d : ZMod M} (hg : Spans {0,d} univ) : ∃ u, u*d=1 := by
  classical
  let H := univ.filter (fun z => ∃ u : ZMod M, u*d = z)
  have hm (x) : x ∈ H ↔ ∃ u : ZMod M, u*d = x := by simp [H]
  have hz : 0 ∈ H := (hm _).mpr ⟨0,zero_mul _⟩
  have hd : d ∈ H := (hm _).mpr ⟨1,one_mul _⟩
  have hh : GroupSet H := by
    apply group_of_closed hz
    intro z h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
    obtain ⟨v,rfl⟩ := (hm _).mp hx
    obtain ⟨w,rfl⟩ := (hm _).mp hy
    exact (hm _).mpr ⟨v+w,add_mul _ _ _⟩
  exact (hm 1).mp (hg hh (insert_subset hz (singleton_subset_iff.mpr hd)) (mem_univ _))

end Early.SumProduct.Index
end
