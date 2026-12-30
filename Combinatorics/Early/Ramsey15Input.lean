import Early.Ramsey15Clauses
import Early.Ramsey15Table

/-! Initial clauses of the finite K₁₅ check. All edges receive one
color, triangles are nonmonochromatic, and both pentagons follow
the marked order. -/
open Early.Ramsey.RUP
namespace Early.Ramsey.FKR.Fifteen

def after (i n : ℕ) := (List.range n).filter fun j => i < j

def byPair (n : ℕ) (f : ℕ → ℕ → List ℕ) :=
  (List.range n).flatMap fun i => (after i n).flatMap (f i)

def triangles (i j : ℕ) :=
  (after j 15).flatMap fun k => (List.range 3).map (triangle i j k)

def around := (after 0 15).map fun i => lit 0 i (i/5)
def pent (s d : ℕ) := byPair 5 fun i j => [lit (s+i) (s+j) (cycleColor i j d)]
def marked := (after 1 15).map fun i => if red i then lit 1 i 0 else neg 1 i 0

def input := byPair 15 edge ++ byPair 15 triangles ++ around ++ pent 5 2 ++ pent 10 1 ++ marked

theorem after_mem {i j n : ℕ} (h : j ∈ after i n) : i < j ∧ j < n := by
  simp [after] at h
  exact h.symm

theorem pair_holds {n : ℕ} {c : Paint} {f : ℕ → ℕ → List ℕ}
    (h : ∀ i j, i < j → j < n → ∀ a ∈ f i j, Holds (valid c) a) :
    ∀ a ∈ byPair n f, Holds (valid c) a := by
  intro a ha
  obtain ⟨i,_,hh⟩ := List.mem_flatMap.mp ha
  obtain ⟨j,hj,hf⟩ := List.mem_flatMap.mp hh
  exact h i j (after_mem hj).1 (after_mem hj).2 _ hf

theorem pent_holds {s d : ℕ} {c : Paint} (hs : s ≤ 10) (hd : d < 3)
    (h : ∀ i j, i < j → j < 5 → (c (s+i) (s+j)).val = cycleColor i j d) :
    ∀ a ∈ pent s d, Holds (valid c) a := by
  apply pair_holds
  intro i j hi hj a ha
  simp only [List.mem_singleton] at ha
  subst a
  exact holds_lit (by omega) (by unfold cycleColor; split <;> omega) (h i j hi hj)

theorem input_holds {c : Paint} (hc : Fixed c) : ∀ a ∈ input, Holds (valid c) a := by
  simp only [input,List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨pair_holds (fun i j hi hj => holds_edge c (by omega)),?_⟩,?_⟩,
    pent_holds (by decide) (by decide) hc.blue⟩,pent_holds (by decide) (by decide) hc.green⟩,?_⟩
  · apply pair_holds
    intro i j hi hj a ha
    obtain ⟨k,hk,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    exact holds_triangle hc hi (after_mem hk).1 (after_mem hk).2 (List.mem_range.mp hd)
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi,hj⟩ := after_mem hi
    exact holds_lit (by decide) (by omega) (hc.first i hi hj)
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hi,hj⟩ := after_mem hi
  split
  · next he => exact holds_lit (by decide) (by decide) ((hc.second i hi hj).mpr he)
  · next he => exact holds_neg (by decide) (by decide) (mt (hc.second i hi hj).mp he)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem input_ok : prefixOK db 0 input = true := by decide +kernel

set_option maxRecDepth 12000 in
theorem before {c : Paint} (hc : Fixed c) : Before (valid c) db 1832 := by
  rw [← show input.length = 1832 by decide +kernel]
  exact initial (input_holds hc) input_ok

end Early.Ramsey.FKR.Fifteen
