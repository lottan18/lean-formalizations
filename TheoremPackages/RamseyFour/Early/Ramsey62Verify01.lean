import Early.Ramsey62Search

/-! Direct kernel evaluation of the indicated simultaneous pullbacks. -/

namespace Early.Ramsey.FKR.Code
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 10000

private theorem check01_0 : check false true [(3,3),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check01_1 : check false true [(3,2),(2,3),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check01_2 : check false true [(3,13),(2,7),(1,10),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check01_3 : check false true [(10,10),(2,2),(1,1),(0,0)] [(0,0),(1,1),(2,2)] = true := by decide +kernel
private theorem check01_4 : check false true [(10,15),(2,3),(1,1),(0,0)] [(0,0),(1,1)] = true := by decide +kernel
private theorem check01_5 : check false true [(10,8),(2,7),(1,10),(0,0)] [(0,0),(1,10)] = true := by decide +kernel
private theorem check01_6 : check false true [(10,8),(2,2),(1,12),(0,0)] [(0,0),(1,12)] = true := by decide +kernel
private theorem check01_7 : check false true [(10,8),(2,7),(1,12),(0,0)] [(0,0),(1,12)] = true := by decide +kernel
private theorem check01_8 : check false true [(10,15),(2,7),(1,12),(0,0)] [(0,0),(1,12)] = true := by decide +kernel
private theorem check01_9 : check false true [(13,13),(10,10),(2,2),(1,1),(0,0)] [(0,0),(10,10),(13,13)] = true := by decide +kernel
private theorem check01_10 : check false true [(13,11),(10,15),(2,3),(1,1),(0,0)] [(0,0),(2,3),(10,15)] = true := by decide +kernel
private theorem check01_11 : check false true [(13,11),(10,8),(2,7),(1,10),(0,0)] [(0,0),(1,10),(2,7)] = true := by decide +kernel
private theorem check01_12 : check false true [(13,3),(10,8),(2,2),(1,12),(0,0)] [(0,0),(1,12),(13,3)] = true := by decide +kernel
private theorem check01_13 : check false true [(13,13),(10,15),(2,7),(1,12),(0,0)] [(0,0),(1,12),(10,15)] = true := by decide +kernel
private theorem check01_14 : check false true [(11,11),(8,8),(3,3),(2,2),(1,1),(0,0)] [(1,1)] = true := by decide +kernel
private theorem check01_15 : check false true [(15,12),(8,8),(3,3),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check01_16 : check false true [(15,8),(8,12),(3,2),(2,3),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check01_17 : check false true [(15,12),(8,15),(3,13),(2,7),(1,10),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check01_18 : check false true [(13,13),(10,10),(4,4),(2,2),(1,1),(0,0)] [(4,4)] = true := by decide +kernel
private theorem check01_19 : check false true [(13,11),(10,15),(4,6),(2,3),(1,1),(0,0)] [(4,6)] = true := by decide +kernel
private theorem check01_20 : check false true [(13,11),(10,8),(4,14),(2,7),(1,10),(0,0)] [(4,14)] = true := by decide +kernel
private theorem check01_21 : check false true [(13,3),(10,8),(4,5),(2,2),(1,12),(0,0)] [(4,5)] = true := by decide +kernel
private theorem check01_22 : check false true [(13,13),(10,15),(4,9),(2,7),(1,12),(0,0)] [(4,9)] = true := by decide +kernel
private theorem check01_23 : check false true [(12,1),(11,2),(4,14),(2,7),(1,10),(0,0)] [(2,7)] = true := by decide +kernel
theorem verified01 (m : Layout) (h : m ∈ reduced false true) : ∃ g, check false true m g = true := by
  simp only [reduced, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,check01_0⟩
  · exact ⟨_,check01_1⟩
  · exact ⟨_,check01_2⟩
  · exact ⟨_,check01_3⟩
  · exact ⟨_,check01_4⟩
  · exact ⟨_,check01_5⟩
  · exact ⟨_,check01_6⟩
  · exact ⟨_,check01_7⟩
  · exact ⟨_,check01_8⟩
  · exact ⟨_,check01_9⟩
  · exact ⟨_,check01_10⟩
  · exact ⟨_,check01_11⟩
  · exact ⟨_,check01_12⟩
  · exact ⟨_,check01_13⟩
  · exact ⟨_,check01_14⟩
  · exact ⟨_,check01_15⟩
  · exact ⟨_,check01_16⟩
  · exact ⟨_,check01_17⟩
  · exact ⟨_,check01_18⟩
  · exact ⟨_,check01_19⟩
  · exact ⟨_,check01_20⟩
  · exact ⟨_,check01_21⟩
  · exact ⟨_,check01_22⟩
  · exact ⟨_,check01_23⟩
end Early.Ramsey.FKR.Code
