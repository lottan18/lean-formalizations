import Early.Ramsey62Search

/-! Direct kernel evaluation of the indicated simultaneous pullbacks. -/

namespace Early.Ramsey.FKR.Code
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 10000

private theorem check11_0 : check true true [(3,3),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_1 : check true true [(3,2),(2,3),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_2 : check true true [(3,13),(2,7),(1,10),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_3 : check true true [(10,10),(2,2),(1,1),(0,0)] [(0,0),(1,1)] = true := by decide +kernel
private theorem check11_4 : check true true [(10,15),(2,3),(1,1),(0,0)] [(0,0),(1,1)] = true := by decide +kernel
private theorem check11_5 : check true true [(10,8),(2,7),(1,10),(0,0)] [(0,0),(1,10)] = true := by decide +kernel
private theorem check11_6 : check true true [(10,8),(2,2),(1,12),(0,0)] [(0,0),(1,12)] = true := by decide +kernel
private theorem check11_7 : check true true [(10,8),(2,7),(1,12),(0,0)] [(0,0),(1,12)] = true := by decide +kernel
private theorem check11_8 : check true true [(10,15),(2,7),(1,12),(0,0)] [(0,0),(1,12)] = true := by decide +kernel
private theorem check11_9 : check true true [(13,13),(2,2),(1,1),(0,0)] [(0,0),(1,1)] = true := by decide +kernel
private theorem check11_10 : check true true [(13,11),(2,3),(1,1),(0,0)] [(0,0),(1,1)] = true := by decide +kernel
private theorem check11_11 : check true true [(13,11),(2,7),(1,10),(0,0)] [(0,0),(1,10)] = true := by decide +kernel
private theorem check11_12 : check true true [(13,3),(2,2),(1,12),(0,0)] [(0,0),(1,12)] = true := by decide +kernel
private theorem check11_13 : check true true [(13,13),(2,2),(1,12),(0,0)] [(0,0),(1,12)] = true := by decide +kernel
private theorem check11_14 : check true true [(13,13),(2,7),(1,12),(0,0)] [(0,0),(1,12)] = true := by decide +kernel
private theorem check11_15 : check true true [(6,6),(4,4),(1,1),(0,0)] [(0,0),(1,1),(4,4),(6,6)] = true := by decide +kernel
private theorem check11_16 : check true true [(6,4),(4,6),(1,1),(0,0)] [(0,0),(4,6)] = true := by decide +kernel
private theorem check11_17 : check true true [(12,8),(4,4),(1,1),(0,0)] [(0,0),(12,8)] = true := by decide +kernel
private theorem check11_18 : check true true [(12,12),(4,4),(1,1),(0,0)] [(0,0),(12,12)] = true := by decide +kernel
private theorem check11_19 : check true true [(12,12),(4,6),(1,1),(0,0)] [(0,0),(4,6)] = true := by decide +kernel
private theorem check11_20 : check true true [(12,12),(4,4),(1,10),(0,0)] [(0,0),(12,12)] = true := by decide +kernel
private theorem check11_21 : check true true [(12,10),(4,5),(1,12),(0,0)] [(0,0),(1,12)] = true := by decide +kernel
private theorem check11_22 : check true true [(12,1),(4,9),(1,12),(0,0)] [(0,0),(1,12)] = true := by decide +kernel
private theorem check11_23 : check true true [(9,9),(8,8),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_24 : check true true [(9,6),(8,12),(1,10),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_25 : check true true [(9,6),(8,10),(1,12),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_26 : check true true [(13,13),(10,10),(2,2),(1,1),(0,0)] [] = true := by decide +kernel
private theorem check11_27 : check true true [(13,11),(10,15),(2,3),(1,1),(0,0)] [(0,0),(13,11)] = true := by decide +kernel
private theorem check11_28 : check true true [(13,11),(10,8),(2,7),(1,10),(0,0)] [(1,10),(13,11)] = true := by decide +kernel
private theorem check11_29 : check true true [(13,3),(10,8),(2,2),(1,12),(0,0)] [(0,0),(1,12)] = true := by decide +kernel
private theorem check11_30 : check true true [(13,13),(10,15),(2,7),(1,12),(0,0)] [(0,0),(2,7)] = true := by decide +kernel
private theorem check11_31 : check true true [(11,11),(8,8),(3,3),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_32 : check true true [(12,12),(8,8),(3,3),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_33 : check true true [(12,8),(8,12),(3,2),(2,3),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_34 : check true true [(12,12),(8,15),(3,13),(2,7),(1,10),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_35 : check true true [(14,14),(12,12),(3,3),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_36 : check true true [(11,11),(5,5),(4,4),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_37 : check true true [(15,15),(6,6),(4,4),(2,2),(1,1),(0,0)] [(2,2)] = true := by decide +kernel
private theorem check11_38 : check true true [(9,9),(7,7),(4,4),(2,2),(1,1),(0,0)] [(1,1)] = true := by decide +kernel
private theorem check11_39 : check true true [(9,5),(7,3),(4,14),(2,7),(1,10),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_40 : check true true [(9,6),(7,11),(4,5),(2,2),(1,12),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_41 : check true true [(15,15),(7,7),(4,4),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check11_42 : check true true [(15,15),(9,9),(4,4),(2,2),(1,1),(0,0)] [(2,2)] = true := by decide +kernel
private theorem check11_43 : check true true [(13,13),(10,10),(4,4),(2,2),(1,1),(0,0)] [(4,4)] = true := by decide +kernel
private theorem check11_44 : check true true [(13,11),(10,15),(4,6),(2,3),(1,1),(0,0)] [(4,6)] = true := by decide +kernel
private theorem check11_45 : check true true [(13,11),(10,8),(4,14),(2,7),(1,10),(0,0)] [(4,14)] = true := by decide +kernel
private theorem check11_46 : check true true [(13,3),(10,8),(4,5),(2,2),(1,12),(0,0)] [(4,5)] = true := by decide +kernel
private theorem check11_47 : check true true [(13,13),(10,15),(4,9),(2,7),(1,12),(0,0)] [(4,9)] = true := by decide +kernel
private theorem check11_48 : check true true [(12,12),(11,11),(4,4),(2,2),(1,1),(0,0)] [(4,4)] = true := by decide +kernel
private theorem check11_49 : check true true [(15,15),(9,9),(5,5),(2,2),(1,1),(0,0)] [(0,0),(1,1)] = true := by decide +kernel
theorem verified11 (m : Layout) (h : m ∈ reduced true true) : ∃ g, check true true m g = true := by
  simp only [reduced, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,check11_0⟩
  · exact ⟨_,check11_1⟩
  · exact ⟨_,check11_2⟩
  · exact ⟨_,check11_3⟩
  · exact ⟨_,check11_4⟩
  · exact ⟨_,check11_5⟩
  · exact ⟨_,check11_6⟩
  · exact ⟨_,check11_7⟩
  · exact ⟨_,check11_8⟩
  · exact ⟨_,check11_9⟩
  · exact ⟨_,check11_10⟩
  · exact ⟨_,check11_11⟩
  · exact ⟨_,check11_12⟩
  · exact ⟨_,check11_13⟩
  · exact ⟨_,check11_14⟩
  · exact ⟨_,check11_15⟩
  · exact ⟨_,check11_16⟩
  · exact ⟨_,check11_17⟩
  · exact ⟨_,check11_18⟩
  · exact ⟨_,check11_19⟩
  · exact ⟨_,check11_20⟩
  · exact ⟨_,check11_21⟩
  · exact ⟨_,check11_22⟩
  · exact ⟨_,check11_23⟩
  · exact ⟨_,check11_24⟩
  · exact ⟨_,check11_25⟩
  · exact ⟨_,check11_26⟩
  · exact ⟨_,check11_27⟩
  · exact ⟨_,check11_28⟩
  · exact ⟨_,check11_29⟩
  · exact ⟨_,check11_30⟩
  · exact ⟨_,check11_31⟩
  · exact ⟨_,check11_32⟩
  · exact ⟨_,check11_33⟩
  · exact ⟨_,check11_34⟩
  · exact ⟨_,check11_35⟩
  · exact ⟨_,check11_36⟩
  · exact ⟨_,check11_37⟩
  · exact ⟨_,check11_38⟩
  · exact ⟨_,check11_39⟩
  · exact ⟨_,check11_40⟩
  · exact ⟨_,check11_41⟩
  · exact ⟨_,check11_42⟩
  · exact ⟨_,check11_43⟩
  · exact ⟨_,check11_44⟩
  · exact ⟨_,check11_45⟩
  · exact ⟨_,check11_46⟩
  · exact ⟨_,check11_47⟩
  · exact ⟨_,check11_48⟩
  · exact ⟨_,check11_49⟩
end Early.Ramsey.FKR.Code
