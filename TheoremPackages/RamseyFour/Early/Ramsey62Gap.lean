import Early.Ramsey62Global
import Early.RamseyTransfer

/-! The numerical input for (8) and Corollary 7.2. -/
open Finset Filter
namespace Early.Ramsey.FKR

theorem numerical_of_no_host (h : ∀ c : Host, ¬ Good c) : number 4 3 (by decide) ≤ 62 := by
  classical
  unfold number
  apply Nat.find_min'
  intro s hs c
  obtain ⟨a,ha,he⟩ := le_card_iff_exists_subset_card.mp hs
  let f : V ↪o ℕ := a.orderEmbOfFin he
  have hf (i) : f i ∈ s := ha (a.orderEmbOfFin_mem he i)
  let g : ℕ → ℕ → C := fun x y => c (min x y) (max x y)
  have sym (x y) : g x y = g y x := by unfold g; rw [min_comm,max_comm]
  apply Classical.byContradiction
  intro hn
  apply h (fun i j => g (f i) (f j))
  refine ⟨fun _ _ => sym _ _,?_⟩
  intro i j k hij hik hjk h₁ h₂
  have eij := f.injective.ne hij
  have eik := f.injective.ne hik
  have ejk := f.injective.ne hjk
  apply hn
  refine ⟨g (f i) (f j),{f i,f j,f k},insert_subset (hf i)
    (insert_subset (hf j) (singleton_subset_iff.mpr (hf k))),?_,?_⟩
  · simp [eij,eik,ejk]
  intro x hx y hy hxy
  rw [show c x y = g x y by simp [g,min_eq_left hxy.le,max_eq_right hxy.le]]
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  · exact (lt_irrefl _ hxy).elim
  · rfl
  · exact h₁.symm
  · exact sym _ _
  · exact (lt_irrefl _ hxy).elim
  · exact h₂.symm
  · exact (sym _ _).trans h₁.symm
  · exact (sym _ _).trans h₂.symm
  · exact (lt_irrefl _ hxy).elim

lemma four_le_deficit (h : number 4 3 (by decide) ≤ 62) : 4 ≤ deficit := by
  unfold deficit triangle
  have he : (number 4 3 (by decide):ℝ) ≤ 62 := by exact_mod_cast h
  linarith

theorem numerical_corollary_7_2 (h : number 4 3 (by decide) ≤ 62) {d : ℕ} (hd : 2 ≤ d) :
    DiagonalUpper d ((3+Real.exp 1)/2 - 1/12) := by
  obtain ⟨e,he,hb⟩ := corollary_7_2 hd
  refine ⟨e,he,?_⟩
  filter_upwards [hb, he.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with r hr hr'
  refine hr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (diagonalCoeff_pos r d).le) ?_)
  · linarith [four_le_deficit h]
  · change -1 < e r at hr'
    linarith

end Early.Ramsey.FKR
