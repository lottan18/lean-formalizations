import Early.Prune
open Finset
namespace Early.Differences

def SquareOne (n : ℕ) : Prop := ∃ a : ℕ, 0 < a ∧ n = a^2 + 1

def small (n : ℕ) := [2,5,10,17,26,37].contains n

theorem small_spec (n : ℕ) (h : small n) : 0 < n ∧ SquareOne n := by
  simp [small] at h
  rcases h with h|h|h|h|h|h <;> subst n <;> refine ⟨by decide,?_⟩
  · exact ⟨1,by decide,by decide⟩
  · exact ⟨2,by decide,by decide⟩
  · exact ⟨3,by decide,by decide⟩
  · exact ⟨4,by decide,by decide⟩
  · exact ⟨5,by decide,by decide⟩
  · exact ⟨6,by decide,by decide⟩

def extra (n : ℕ) :=
  if 27 < n then 0 else
    (if [2,3,5,6,8,9,10,11,12,17,18,20,21,23,24,25,26,27].contains n then 1 else 0) +
    (if n = 9 ∨ n = 24 then 1 else 0)

def formula (n : ℕ) := (n+2)/3 + extra n

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem initial (n : ℕ) (hn : n ≤ 42) :
    prune small formula n n (List.range n).reverse (formula n) = true := by
  interval_cases n <;> decide +kernel

theorem upper (n : ℕ) : Bound SquareOne n (formula n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 42
    · intro A ha hf
      exact cached formula n ih small small_spec _ _ (initial n h)
        (fun a h => List.mem_reverse.mpr (List.mem_range.mpr (mem_range.mp (ha h)))) hf
    have ht := (ih 15 (by omega)).add (ih (n-15) (by omega))
    rw [show 15+(n-15)=n by omega,show formula 15 = 5 by decide,
      show 5+formula (n-15)=formula n by
        simp only [formula,extra,if_pos (show 27 < n-15 by omega),if_pos (show 27 < n by omega)]
        omega] at ht
    exact ht

end Early.Differences
