import Early.Ramsey62Search

/-! Direct kernel evaluation of the indicated simultaneous pullbacks. -/

namespace Early.Ramsey.FKR.Code
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 10000

private theorem check10_0 : check true false [(3,3),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check10_1 : check true false [(10,10),(2,2),(1,1),(0,0)] [(0,0),(1,1),(2,2)] = true := by decide +kernel
private theorem check10_2 : check true false [(13,13),(2,2),(1,1),(0,0)] [(0,0),(1,1)] = true := by decide +kernel
private theorem check10_3 : check true false [(12,8),(4,4),(1,1),(0,0)] [(0,0),(1,1)] = true := by decide +kernel
private theorem check10_4 : check true false [(9,9),(8,8),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check10_5 : check true false [(13,13),(10,10),(2,2),(1,1),(0,0)] [(0,0),(10,10),(13,13)] = true := by decide +kernel
private theorem check10_6 : check true false [(11,11),(8,8),(3,3),(2,2),(1,1),(0,0)] [(1,1)] = true := by decide +kernel
private theorem check10_7 : check true false [(12,15),(8,8),(3,3),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check10_8 : check true false [(9,9),(7,7),(4,4),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check10_9 : check true false [(13,13),(10,10),(4,4),(2,2),(1,1),(0,0)] [(4,4)] = true := by decide +kernel
private theorem check10_10 : check true false [(15,12),(9,9),(5,6),(2,2),(1,1),(0,0)] [(1,1)] = true := by decide +kernel
theorem verified10 (m : Layout) (h : m ∈ reduced true false) : ∃ g, check true false m g = true := by
  simp only [reduced, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,check10_0⟩
  · exact ⟨_,check10_1⟩
  · exact ⟨_,check10_2⟩
  · exact ⟨_,check10_3⟩
  · exact ⟨_,check10_4⟩
  · exact ⟨_,check10_5⟩
  · exact ⟨_,check10_6⟩
  · exact ⟨_,check10_7⟩
  · exact ⟨_,check10_8⟩
  · exact ⟨_,check10_9⟩
  · exact ⟨_,check10_10⟩
end Early.Ramsey.FKR.Code
