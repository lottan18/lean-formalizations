import Early.RamseyPair

/-! Theorem 3.3 and Corollary 3.5. A choice of two largest entries
replaces sorting the list after every decrement. -/
noncomputable section
open Finset
namespace Early.Ramsey
variable {r d : ℕ} {x : State r} {i j : Fin r}

lemma Top.small (h : Top x i j) (ha : (active x).card ≤ 1) :
    mainTerm x ≤ b (x i) (x j)*C x := by
  have hu : active x ⊆ {i} := by
    intro l hl
    apply mem_singleton.mpr
    by_contra hli
    have hi := mem_active.mpr ((mem_active.mp hl).trans_le (h.max _))
    have h₂ := card_le_card (show ({l,i} : Finset (Fin r)) ⊆ active x from
      insert_subset hl (singleton_subset_iff.mpr hi))
    rw [card_pair hli] at h₂
    omega
  have hz : x j = 0 := by
    by_contra h0
    exact h.1 (mem_singleton.mp (hu (mem_active.mpr (Nat.pos_of_ne_zero h0)))).symm
  rw [main_small ha,hz]
  rcases (by omega : (active x).card = 0 ∨ (active x).card = 1) with he|he
  · rw [eq_zero_of_active_empty he]
    simp [size,b]
  have hs := eq_of_subset_of_card_le hu (by rw [card_singleton,he])
  rw [size_single hs,C_single hs]
  simp [b,add_comm]

private lemma pair_sum (hi : i ∈ active x) (hj : j ∈ active x) :
    b (x i-1) (x j)*C (down x i) + b (x i) (x j-1)*C (down x j) =
    b (x i) (x j) * (C (down x i) + C (down x j)) := by
  rw [C_down hi,C_down hj]
  have he := b_balance (mem_active.mp hi) (mem_active.mp hj)
  linear_combination (C x / (size x:ℝ)) * he

theorem main_pair (x : State r) : PairBound x := by
  induction x using state_induction with
  | step x ih =>
    intro i j h
    by_cases ha : 2 ≤ (active x).card
    · have hj := h.second_pos ha
      have hi := hj.trans_le h.2.1
      have hi' := mem_active.mpr hi
      have hj' := mem_active.mpr hj
      have hj'' := mem_erase.mpr (show j ≠ i ∧ j ∈ active x from ⟨h.1.symm,hj'⟩)
      have hu := add_le_add (h.down_first hi (ih i hi')) (h.down_second hj (ih j hj'))
      rw [pair_sum hi' hj',mul_add] at hu
      rw [main_step ha,← proposition_2_5 ⟨i,hi'⟩,mul_sum]
      rw [← add_sum_erase _ (fun l => mainTerm (down x l)) hi',
        ← add_sum_erase _ (fun l => mainTerm (down x l)) hj'',
        ← add_sum_erase _ (fun l => b (x i) (x j)*C (down x l)) hi',
        ← add_sum_erase _ (fun l => b (x i) (x j)*C (down x l)) hj'',
        ← add_assoc,← add_assoc]
      refine add_le_add hu (sum_le_sum ?_)
      intro l hl
      obtain ⟨hlj,hl⟩ := mem_erase.mp hl
      obtain ⟨hli,hl⟩ := mem_erase.mp hl
      exact h.down_other hli hlj (ih l hl)
    exact h.small (by omega)

/-- Equation (3). The entries k₁ and k₂ are x i + 2 and x j + 2. -/
theorem theorem_3_3 (h : Top x i j) :
    mainTerm x ≤ ((x i:ℝ)+x j+2)*(x i+x j+1)/(((x i:ℝ)+1)*(x j+1))*C x := by
  rw [← b_eq]
  exact main_pair _ i j h

/-- Equation (4), with d = k−2. -/
theorem diagonal_main (hr : 2 ≤ r) (d : ℕ) :
    mainTerm (diag r d) ≤ (4-2/((d:ℝ)+1))*diagonalCoeff r d := by
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have hh : Top (diag r d) i j := ⟨by simp [i,j],le_rfl,fun _ _ => le_rfl⟩
  have he : b d d = 4-2/((d:ℝ)+1) := by unfold b; field_simp; ring
  simpa only [C_diag,diag_apply,he] using main_pair _ i j hh

theorem corollary_3_5 (hr : 2 ≤ r) (h : ∀ i, 0 < x i) : 3*C x ≤ mainTerm x :=
  lower_main (card_pos.mpr ⟨⟨0,by omega⟩,mem_active.mpr (h _)⟩)

end Early.Ramsey
