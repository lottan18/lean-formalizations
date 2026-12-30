import Early.SumProductMain
import Mathlib.Order.Lattice.Nat

/-! Theorem 1.1. Table 1 is checked directly in the kernel.
The last example in §4 only supplies an upper bound. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

variable {A : Finset ℕ} {k s p : ℕ}

def scores (k : ℕ) := {m | ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card=k ∧ score A=m}

noncomputable def SP (k : ℕ) := sInf (scores k)

theorem attained (k : ℕ) : SP k ∈ scores k := by
  apply Nat.sInf_mem
  let A := (range k).image Nat.succ
  refine ⟨score A,A,?_,?_,rfl⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact Nat.succ_pos _
  · rw [show A = _ from rfl,card_image_of_injective _ Nat.succ_injective,card_range]

theorem SP_le (hp : ∀ a ∈ A, 0 < a) (hk : A.card=k) : SP k ≤ score A :=
  Nat.sInf_le (s := scores k) ⟨A,hp,hk,rfl⟩

theorem corollary_2_5_lower (k : ℕ) : 3*k-3 ≤ SP k := by
  obtain ⟨A,hp,hk,he⟩ := attained k
  rw [←he,←hk]
  exact score_lower hp

theorem corollary_3_4 (hk : 8 ≤ k) : 3*k-2 ≤ SP k := by
  obtain ⟨A,hp,hk',he⟩ := attained k
  rw [←he,←hk']
  exact score_lower_eight hp (by omega)

def row (k : ℕ) (A : Finset ℕ) (s p : ℕ) :=
  (∀ a ∈ A, 0 < a) ∧ A.card=k ∧ (A+A).card=s ∧ (A*A).card=p

instance (k : ℕ) (A : Finset ℕ) (s p : ℕ) : Decidable (row k A s p) := by
  unfold row
  infer_instance

theorem row.upper (h : row k A s p) : SP k ≤ max s p := by
  obtain ⟨hp,hk,hs,hp'⟩ := h
  rw [←hs,←hp']
  exact SP_le hp hk

set_option maxHeartbeats 1000000

theorem table_1 : row 1 {1} 1 1 := by decide +kernel
theorem table_2 : row 2 {1,2} 3 3 := by decide +kernel
theorem table_3 : row 3 {1,2,3} 5 6 := by decide +kernel
theorem table_4 : row 4 {1,2,3,4} 7 9 := by decide +kernel
theorem table_5 : row 5 {1,2,3,4,6} 10 12 := by decide +kernel
theorem table_6 : row 6 {1,2,3,4,6,8} 13 15 := by decide +kernel
theorem table_7 : row 7 {1,2,3,4,6,8,12} 18 18 := by decide +kernel
theorem table_8 : row 8 {1,2,3,4,6,8,9,12} 20 22 := by decide +kernel
theorem table_9 : row 9 {1,2,3,4,6,8,9,12,16} 25 25 := by decide +kernel
theorem table_10 : row 10 {1,2,3,4,6,8,9,12,16,18} 30 29 := by decide +kernel

theorem sp_one : SP 1 = 1 := by
  apply Nat.le_antisymm table_1.upper
  obtain ⟨A,_,hk,he⟩ := attained 1
  have hn : A.Nonempty := card_pos.mp (by omega)
  rw [←he]
  exact le_max_of_le_left (card_pos.mpr (hn.add hn))

theorem theorem_1_1 (hk : 2 ≤ k) (hl : k ≤ 9) :
    SP k = if k ≤ 7 then 3*k-3 else 3*k-2 := by
  apply Nat.le_antisymm
  · interval_cases k
    · exact table_2.upper
    · exact table_3.upper
    · exact table_4.upper
    · exact table_5.upper
    · exact table_6.upper
    · exact table_7.upper
    · exact table_8.upper
    · exact table_9.upper
  · split
    · exact corollary_2_5_lower _
    · exact corollary_3_4 (by omega)

theorem example_10 : SP 10 ≤ 30 := table_10.upper

end Early.SumProduct
