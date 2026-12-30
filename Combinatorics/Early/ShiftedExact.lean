import Early.Shifted
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! arXiv:2508.03650v1, Theorem 1.3. We translate [1,N] by −1.
The ten elements at N = 24 also certify every exceptional prefix. -/
open Finset
namespace Early.Differences

def witness : Finset ℕ := {0,1,4,7,8,15,16,19,22,23}

private theorem witness_free : Free SquareOne witness := by
  have hc : ∀ a ∈ witness, ∀ b ∈ witness, small (a-b) = false := by decide +kernel
  intro a ha b hb h
  rintro ⟨i,hi,he⟩
  have hu : a < 24 := (show ∀ a ∈ witness, a < 24 by decide +kernel) _ ha
  have hlt : i < 5 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  have ht := hc a ha b hb
  rw [he] at ht
  interval_cases i <;> contradiction

private theorem witness_sizes (n : ℕ) (he : extra n ≠ 0) :
    (witness.filter fun a => a < n).card = formula n := by
  have hle : n ≤ 27 := le_of_not_gt fun h => he (if_pos h)
  interval_cases n <;> revert he <;> decide +kernel

private theorem mod_three (i : ℕ) : (i^2+1)%3 ≠ 0 := by
  rw [Nat.add_mod,Nat.pow_mod]
  have hi := Nat.mod_lt i (by decide : 0 < 3)
  interval_cases i%3 <;> decide

theorem theorem_1_3 (n : ℕ) : Sharp SquareOne n (formula n) := by
  refine ⟨upper n,?_⟩
  by_cases he : extra n = 0
  · let f := fun k : ℕ => 3*k
    refine ⟨(range ((n+2)/3)).image f,?_,?_,?_⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      have := mem_range.mp ha
      apply mem_range.mpr
      unfold f
      omega
    · intro x hx y hy _
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      rintro ⟨i,_,hi⟩
      exact mod_three i (by unfold f at hi; omega)
    · rw [card_image_of_injective _ (by intro x y; unfold f;omega),card_range,formula,he,add_zero]
  · exact ⟨_,fun _ ha => mem_range.mpr (mem_filter.mp ha).2,
      fun a ha b hb => witness_free a (mem_filter.mp ha).1 b (mem_filter.mp hb).1,
      witness_sizes n he⟩

end Early.Differences
