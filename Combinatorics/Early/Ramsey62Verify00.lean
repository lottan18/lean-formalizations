import Early.Ramsey62Search

/-! Direct kernel evaluation of the indicated simultaneous pullbacks. -/

namespace Early.Ramsey.FKR.Code
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 10000

private theorem check00_0 : check false false [(3,3),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check00_1 : check false false [(10,10),(2,2),(1,1),(0,0)] [(0,0),(1,1)] = true := by decide +kernel
private theorem check00_2 : check false false [(13,13),(10,10),(2,2),(1,1),(0,0)] [] = true := by decide +kernel
private theorem check00_3 : check false false [(11,11),(8,8),(3,3),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check00_4 : check false false [(15,15),(8,8),(3,3),(2,2),(1,1),(0,0)] [(0,0)] = true := by decide +kernel
private theorem check00_5 : check false false [(13,13),(10,10),(4,4),(2,2),(1,1),(0,0)] [(4,4)] = true := by decide +kernel
private theorem check00_6 : check false false [(12,12),(11,11),(4,4),(2,2),(1,1),(0,0)] [(0,0),(2,2)] = true := by decide +kernel
theorem verified00 (m : Layout) (h : m ∈ reduced false false) : ∃ g, check false false m g = true := by
  simp only [reduced, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,check00_0⟩
  · exact ⟨_,check00_1⟩
  · exact ⟨_,check00_2⟩
  · exact ⟨_,check00_3⟩
  · exact ⟨_,check00_4⟩
  · exact ⟨_,check00_5⟩
  · exact ⟨_,check00_6⟩
end Early.Ramsey.FKR.Code
