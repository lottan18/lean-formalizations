import Early.Ramsey62Candidates
import Early.Ramsey62Action

/-! Exhaustive overlap shapes. The kernel compares two truth tables, one
obtained from the degree test and one from the listed representative orbits. -/

open Finset
namespace Early.Ramsey.FKR
def representatives (t : Bool) : List (List P) :=
  if t then [[0, 1, 2, 3], [0, 1, 2, 10], [0, 1, 2, 13], [0, 1, 4, 6], [0, 1, 4, 12], [0, 1, 8, 9], [0, 1, 2, 10, 13], [0, 1, 2, 3, 8, 11], [0, 1, 2, 3, 8, 12], [0, 1, 2, 3, 12, 14], [0, 1, 2, 4, 5, 11], [0, 1, 2, 4, 6, 15], [0, 1, 2, 4, 7, 9], [0, 1, 2, 4, 7, 15], [0, 1, 2, 4, 9, 15], [0, 1, 2, 4, 10, 13], [0, 1, 2, 4, 11, 12], [0, 1, 2, 5, 9, 15]]
  else [[0, 1, 2, 3], [0, 1, 2, 10], [0, 1, 2, 10, 13], [0, 1, 2, 3, 8, 11], [0, 1, 2, 3, 8, 15], [0, 1, 2, 4, 10, 13], [0, 1, 2, 4, 11, 12]]

namespace Bits

def oneSet (l : List P) := (1 : ℕ) <<< pack l

def orbit (t : Bool) (s : List P) :=
  join (fun e : Hue => join (fun x : P => join
    (fun r : Turn => oneSet (s.map (act t e x r)))
    (if t then [0,1] else List.finRange 10)) positions) (List.finRange 6)

def covered (t : Bool) := join (orbit t) (representatives t)

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

lemma exact_cover (t : Bool) : good t = covered t := by
  cases t
  · rw [identify0]; decide +kernel
  · rw [identify1]; decide +kernel

lemma cover (t : Bool) (s : Finset P) (h : Eligible t s) :
    ∃ l ∈ representatives t, ∃ (e : Hue) (x : P) (r : Turn),
      s = (l.map (act t e x r)).toFinset := by
  have he := (good_spec s t).mpr h
  rw [exact_cover,covered,join_spec] at he
  obtain ⟨l,hl,he⟩ := he
  simp only [orbit,join_spec] at he
  obtain ⟨e,_,x,_,r,_,he⟩ := he
  simp only [oneSet,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at he
  refine ⟨l,hl,e,x,r,?_⟩
  ext p
  rw [List.mem_toFinset,← pack_mem,he,pack_mem,mem_toList]

end Bits
end Early.Ramsey.FKR
