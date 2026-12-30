import Early.Differences
import Mathlib.Tactic.NormNum.Prime
open Finset
namespace Early.Differences

def smallPrime (x : ℕ) : Bool := [2,3,5,7,11,13,17,19].contains x

theorem smallPrime_spec (n : ℕ) (h : smallPrime n) : 0 < n ∧ n.Prime := by
  simp [smallPrime] at h
  rcases h with h|h|h|h|h|h|h|h <;> subst n <;> norm_num

theorem eight : Bound Nat.Prime 8 2 := by
  apply base smallPrime smallPrime_spec
  decide +kernel

theorem ten : Bound Nat.Prime 10 3 := by
  apply base smallPrime smallPrime_spec
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem twenty : Bound Nat.Prime 20 5 := by
  apply base smallPrime smallPrime_spec
  decide +kernel
def primeCount (n : ℕ) := (n+3)/4 +
    if (2 ≤ n ∧ n ≤ 4) ∨ (11 ≤ n ∧ n ≤ 12) then 1 else 0

theorem primeUpper (n : ℕ) : Bound Nat.Prime n (primeCount n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 1
    · intro A ha _
      have hh := card_le_card ha
      rw [card_range] at hh
      unfold primeCount
      split <;> omega
    by_cases h8 : n ≤ 8
    · rw [show primeCount n = 2 by unfold primeCount;split <;> omega]
      exact eight.mono h8
    by_cases h10 : n ≤ 10
    · rw [show primeCount n = 3 by unfold primeCount;split <;> omega]
      exact ten.mono h10
    by_cases h16 : n ≤ 16
    · rw [show primeCount n = 4 by unfold primeCount;split <;> omega]
      exact (eight.add eight).mono (by omega)
    by_cases h20 : n ≤ 20
    · rw [show primeCount n = 5 by unfold primeCount;split <;> omega]
      exact twenty.mono h20
    have ht := eight.add (ih (n-8) (by omega))
    rw [show 8+(n-8) = n by omega,show 2+primeCount (n-8)=primeCount n by
      unfold primeCount;split_ifs <;> omega] at ht
    exact ht

theorem theorem_1_2 (n : ℕ) : Sharp Nat.Prime n (primeCount n) := by
  refine ⟨primeUpper n,?_⟩
  by_cases he : (2 ≤ n ∧ n ≤ 4) ∨ (11 ≤ n ∧ n ≤ 12)
  · rw [primeCount,if_pos he]
    rcases he with he|he
    · refine ⟨{0,1},?_,?_,?_⟩
      · simp [subset_iff];omega
      · norm_num [Free]
      · simp;omega
    · refine ⟨{0,1,9,10},?_,?_,?_⟩
      · simp [subset_iff];omega
      · norm_num [Free]
      · simp;omega
  rw [primeCount,if_neg he,add_zero]
  let f := fun k : ℕ => 4*k
  refine ⟨(range ((n+3)/4)).image f,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have := mem_range.mp ha
    apply mem_range.mpr
    unfold f
    omega
  · intro x hx y hy _ hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    unfold f at hp
    rw [← Nat.mul_sub] at hp
    have ht := (Nat.dvd_prime hp).mp (dvd_mul_right 4 (a-b))
    rcases ht with he|he
    · omega
    rw [← he] at hp
    norm_num at hp
  · rw [card_image_of_injective _ (by intro x y; unfold f;omega),card_range]

end Early.Differences
