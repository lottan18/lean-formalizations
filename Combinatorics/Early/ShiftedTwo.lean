import Early.ShiftedExact

/-! arXiv:2508.03650v1, Theorem 3.2.
The printed strict inequality needs N ≥ 2. For N = 1 the candidate
4j−5 lies outside [1,N], and D(S+2,1) = 1. The construction below
translates the displayed sets by −1, as in the preceding file. -/
open Finset
open scoped Classical
namespace Early.Differences

def SquareTwo (n : ℕ) : Prop := ∃ a : ℕ, 0 < a ∧ n = a^2+2

theorem first_exception : Sharp SquareTwo 1 1 := by
  refine ⟨fun A h _ => (card_le_card h).trans_eq (card_range 1),{0},by decide,?_,by simp⟩
  simp [Free]

lemma sqmod {n : ℕ} (hn : SquareTwo n) : n%4 = 2 ∨ n%4 = 3 := by
  obtain ⟨i,_,rfl⟩ := hn
  rw [Nat.add_mod,Nat.pow_mod]
  have hi := Nat.mod_lt i (by decide : 0 < 4)
  interval_cases i%4 <;> decide

def baseTwo (m : ℕ) := insert 0 ((range m).image fun t => 4*t+1)
lemma baseTwo_mem {x m : ℕ} :
    x ∈ baseTwo m ↔ x = 0 ∨ ∃ i < m, 4*i+1=x := by
  simp [baseTwo]

lemma baseTwo_size (m : ℕ) : (baseTwo m).card = m+1 := by
  rw [baseTwo, card_insert_of_notMem (by simp),
    card_image_of_injective _ (by intro a b h; dsimp at h; omega),card_range]

lemma baseTwo_free (m : ℕ) : Free SquareTwo (baseTwo m) := by
  intro x hx y hy h hs
  have := sqmod hs
  rcases baseTwo_mem.mp hx with rfl|⟨a,_,rfl⟩ <;>
    rcases baseTwo_mem.mp hy with rfl|⟨b,_,rfl⟩ <;> omega

lemma moreTwo_free {m : ℕ} (hm : 0 < m) (h : ¬ SquareTwo (4*m-2)) :
    Free SquareTwo (insert (4*m-2) (baseTwo m)) := by
  intro x hx y hy hxy hs
  rcases mem_insert.mp hx with rfl|hx
  · rcases mem_insert.mp hy with rfl|hy
    · omega
    rcases baseTwo_mem.mp hy with rfl|⟨i,hi,rfl⟩
    · exact h hs
    have := sqmod hs
    omega
  rcases mem_insert.mp hy with rfl|hy
  · rcases baseTwo_mem.mp hx with rfl|⟨i,hi,rfl⟩ <;> omega
  exact baseTwo_free m _ hx _ hy hxy hs

noncomputable def bonus (n : ℕ) :=
  let j := (n+3)/4
  if n%4 = 2 then 1 else
  if n%4 = 1 then (if SquareTwo (4*j-6) then 0 else 1)
  else (if SquareTwo (4*j-2) then 1 else 2)

lemma bonus_size (n : ℕ) :
    (n+3)/4 + bonus n = (n+2)/4 + 1 +
      (if n%4 = 2 ∨ SquareTwo (4*((n+2)/4)-2) then 0 else 1) := by
  by_cases h : n%4 = 2
  · simp only [bonus,if_pos h,if_pos (Or.inl h : n%4=2 ∨ SquareTwo (4*((n+2)/4)-2))]
    omega
  simp only [bonus,h,false_or,if_false]
  by_cases h' : n%4 = 1
  · rw [if_pos h',show 4*((n+3)/4)-6=4*((n+2)/4)-2 by omega]
    split_ifs <;> omega
  rw [if_neg h',show (n+3)/4=(n+2)/4 by omega]
  split_ifs <;> omega

theorem theorem_3_2 {n : ℕ} (hn : 2 ≤ n) :
    ∃ A ⊆ range n, Free SquareTwo A ∧ A.card = (n+3)/4 + bonus n := by
  let m := (n+2)/4
  have hm : 0 < m := by unfold m; omega
  have hb : baseTwo m ⊆ range n := by
    intro x hx
    apply mem_range.mpr
    rcases baseTwo_mem.mp hx with rfl|⟨a,ha,rfl⟩ <;> unfold m at * <;> omega
  rw [bonus_size]
  by_cases he : n%4 = 2 ∨ SquareTwo (4*m-2)
  · rw [if_pos he,add_zero]
    exact ⟨_,hb,baseTwo_free m,baseTwo_size m⟩
  rw [if_neg he]
  push Not at he
  have hs : 4*m-2 ∉ baseTwo m := by
    rw [baseTwo_mem]
    push Not
    exact ⟨by omega, fun i hi => by omega⟩
  refine ⟨_,insert_subset (mem_range.mpr (by unfold m;omega)) hb,moreTwo_free hm he.2,?_⟩
  rw [card_insert_of_notMem hs,baseTwo_size]

/-- The exceptional progression of N in the first sentence. -/
theorem strict_3_2 {n : ℕ} (hn : 2 ≤ n) (h : ∀ k : ℕ, 0 < k → n ≠ 4*k^2+5) :
    ∃ A ⊆ range n, Free SquareTwo A ∧ (n+3)/4 < A.card := by
  obtain ⟨A,hA,hf,hc⟩ := theorem_3_2 hn
  refine ⟨A,hA,hf,?_⟩
  rw [hc]
  apply Nat.lt_add_of_pos_right
  simp only [bonus]
  split_ifs <;> try decide
  rename_i _ h1 h2
  obtain ⟨i,hi,he⟩ := h2
  have heven : i%2 = 0 := by
    have hsq : i^2 % 2 = 0 := by omega
    rw [Nat.pow_mod] at hsq
    have := Nat.mod_lt i (by decide : 0 < 2)
    interval_cases i%2 <;> first | rfl | contradiction
  have hi' : i = 2*(i/2) := by omega
  have hx : i^2 = 4*(i/2)^2 := by
    conv => lhs; rw [hi']
    ring
  exact (h (i/2) (by omega) (by omega)).elim

end Early.Differences
