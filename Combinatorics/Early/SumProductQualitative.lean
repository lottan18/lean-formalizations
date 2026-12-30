import Early.SumProductRepeated

/-! Corollary 3.6(iii). The intersections are scaling invariant,
and the first two types of normalized equations force every pair
of their elements to be in the same orbit. -/
open scoped Pointwise
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y z u v w R : K} {r : ℚ}

section Sums
omit [LinearOrder K] [IsStrictOrderedRing K]

theorem orbit_sum (hz : z ∈ orbit x R + orbit y R) :
    ∃ a b : ℤ, x*R^a+y*R^b=z := by
  obtain ⟨u,⟨a,rfl⟩,v,⟨b,rfl⟩,he⟩ := Set.mem_add.mp hz
  exact ⟨a,b,he⟩

theorem orbit_sorted (hz : z ∈ orbit x R + orbit x R) :
    ∃ a b : ℤ, a≤b ∧ x*R^a+x*R^b=z := by
  obtain ⟨a,b,rfl⟩ := orbit_sum hz
  rcases le_total a b with h|h
  · exact ⟨a,b,h,rfl⟩
  · exact ⟨b,a,h,add_comm _ _⟩

theorem orbit_sum_scale (hr : R ≠ 0) (hz : z ∈ orbit x R + orbit y R) (i : ℤ) :
    z*R^i ∈ orbit x R + orbit y R := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hz
  rw [add_mul]
  exact Set.add_mem_add (orbit_scale hr hu i) (orbit_scale hr hv i)

theorem reps_nonempty (hz : z ∈ orbit x R + orbit y R) : (reps x y R z).Nonempty := by
  obtain ⟨a,b,he⟩ := orbit_sum hz
  exact ⟨_,rep_iff.mpr ⟨a,b,rfl,he⟩⟩

end Sums

theorem orbit_sum_ne (hr : 1 < |R|) (hx : x ≠ 0) (hz : z ∈ orbit x R + orbit x R) :
    z ≠ 0 := by
  obtain ⟨a,b,rfl⟩ := orbit_sum hz
  rw [←mul_add]
  exact mul_ne_zero hx (signed_sum_ne hr _ _)

theorem single_inter (hr : 1 < |R|) (hx : x ≠ 0)
    (hs : ∀ z ∈ (orbit x R + orbit x R) ∩ (orbit u R + orbit v R),
      ∀ w ∈ (orbit x R + orbit x R) ∩ (orbit u R + orbit v R), w ∈ orbit z R) :
    SingleOrbit R ((orbit x R + orbit x R) ∩ (orbit u R + orbit v R)) := by
  by_cases h : (orbit x R + orbit x R) ∩ (orbit u R + orbit v R) = ∅
  · exact Or.inl h
  obtain ⟨z,hz⟩ := Set.nonempty_iff_ne_empty.mpr h
  refine Or.inr ⟨z,orbit_sum_ne hr hx hz.1,Set.Subset.antisymm (hs _ hz) ?_⟩
  rintro w ⟨i,rfl⟩
  exact ⟨orbit_sum_scale (signed_ne hr) hz.1 i,orbit_sum_scale (signed_ne hr) hz.2 i⟩

theorem single_mixed (hr : Regular r) (hx : x ≠ 0) (hs : y ∉ orbit x (r:K)) :
    let B := orbit x (r:K)
    let C := orbit y (r:K)
    SingleOrbit (r:K) ((B+B) ∩ (B+C)) ∧
      ∀ z ∈ (B+B) ∩ (B+C), ∃! p, p ∈ reps x y (r:K) z := by
  have ht := signed_cast (K:=K) hr.1
  constructor
  · apply single_inter ht hx
    intro z hz w hw
    obtain ⟨a,b,hab,hz₁⟩ := orbit_sorted hz.1
    obtain ⟨c,d,hz₂⟩ := orbit_sum hz.2
    obtain ⟨e,f,hef,hw₁⟩ := orbit_sorted hw.1
    obtain ⟨g,h,hw₂⟩ := orbit_sum hw.2
    have hp := parallel_ii hr hx hs hab hef (hz₁.trans hz₂.symm) (hw₁.trans hw₂.symm)
    exact ⟨e-a,move_sum (signed_ne ht) hz₁ hw₁ hp.1⟩
  · intro z hz
    obtain ⟨p,hp⟩ := reps_nonempty hz.2
    refine ⟨p,hp,?_⟩
    intro q hq
    obtain ⟨a,b,hab,hz₁⟩ := orbit_sorted hz.1
    obtain ⟨c,d,rfl,hz₂⟩ := rep_iff.mp hp
    obtain ⟨g,h,rfl,hz₃⟩ := rep_iff.mp hq
    have hu := parallel_ii hr hx hs hab hab (hz₁.trans hz₂.symm) (hz₁.trans hz₃.symm)
    unfold Parallel at hu
    rw [show g=c by omega,show h=d by omega]

theorem corollary_3_6_iii (hr : Regular r) (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : orbit x (r:K) ≠ orbit y (r:K)) :
    let B := orbit x (r:K)
    let C := orbit y (r:K)
    SingleOrbit (r:K) ((B+B) ∩ (C+C)) ∧ SingleOrbit (r:K) ((B+B) ∩ (B+C)) ∧
    SingleOrbit (r:K) ((C+C) ∩ (B+C)) ∧
    ∀ z ∈ ((B+B) ∩ (B+C)) ∪ ((C+C) ∩ (B+C)), ∃! p, p ∈ reps x y (r:K) z := by
  have ht := signed_cast (K:=K) hr.1
  have hu : y ∉ orbit x (r:K) := fun h => hs (orbit_eq (signed_ne ht) h).symm
  obtain ⟨h₁,h₂⟩ := single_mixed hr hx hu
  obtain ⟨h₃,h₄⟩ := single_mixed hr hy (orbit_flip (signed_ne ht) hu)
  rw [add_comm (orbit y (r:K)) (orbit x (r:K))] at h₃ h₄
  refine ⟨?_,h₁,h₃,?_⟩
  · apply single_inter ht hx
    intro z hz w hw
    obtain ⟨a,b,hab,hz₁⟩ := orbit_sorted hz.1
    obtain ⟨c,d,hcd,hz₂⟩ := orbit_sorted hz.2
    obtain ⟨e,f,hef,hw₁⟩ := orbit_sorted hw.1
    obtain ⟨g,h,hgh,hw₂⟩ := orbit_sorted hw.2
    have hp := parallel_i hr hx hu hab hcd hef hgh (hz₁.trans hz₂.symm) (hw₁.trans hw₂.symm)
    exact ⟨e-a,move_sum (signed_ne ht) hz₁ hw₁ hp.1⟩
  · rintro z (hz|hz)
    · exact h₂ z hz
    · obtain ⟨⟨a,b⟩,hp,hq⟩ := h₄ z hz
      refine ⟨(b,a),⟨hp.2.1,hp.1,(add_comm _ _).trans hp.2.2⟩,?_⟩
      rintro ⟨u,v⟩ huv
      have he := hq (v,u) ⟨huv.2.1,huv.1,(add_comm _ _).trans huv.2.2⟩
      exact congrArg Prod.swap he

end Early.SumProduct
