import Early.RamseyClosed
/-! Lemma 4.1 and the two-coordinate step in the proof of Theorem 3.3.
The arguments of b are k₁−2 and k₂−2. -/

noncomputable section
open Finset
namespace Early.Ramsey

def b (a c : ℕ) : ℝ := 2 + (a:ℝ)/(c+1) + (c:ℝ)/(a+1)

lemma b_eq (a c : ℕ) :
    b a c = (a+c+2:ℝ)*(a+c+1)/((a+1:ℝ)*(c+1)) := by
  unfold b
  field_simp
  ring

lemma b_comm (a c : ℕ) : b a c = b c a := by unfold b; ring

lemma b_second {a c : ℕ} (h : c ≤ a) (hc : 0 < c) : b a c ≤ b a (c-1) := by
  have hc0 : 0 < (c:ℝ) := by exact_mod_cast hc
  have h' : (c:ℝ) ≤ a := by exact_mod_cast h
  unfold b
  rw [Nat.cast_sub hc,Nat.cast_one,sub_add_cancel]
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) a]

lemma b_balance {a c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    a*b (a-1) c + c*b a (c-1) = ((a:ℝ)+c)*b a c := by
  have ha0 : 0 < (a:ℝ) := by exact_mod_cast ha
  have hc0 : 0 < (c:ℝ) := by exact_mod_cast hc
  unfold b
  rw [Nat.cast_sub hc,Nat.cast_sub ha,Nat.cast_one,sub_add_cancel,sub_add_cancel]
  field_simp
  ring

variable {r : ℕ} {x : State r} {i j : Fin r}

def Top (x : State r) (i j : Fin r) : Prop :=
  i ≠ j ∧ x j ≤ x i ∧ ∀ l, l ≠ i → x l ≤ x j

lemma Top.max (h : Top x i j) (l : Fin r) : x l ≤ x i :=
  if hl : l = i then hl ▸ le_rfl else (h.2.2 l hl).trans h.2.1

lemma Top.second_pos (h : Top x i j) (ha : 2 ≤ (active x).card) : 0 < x j := by
  by_contra! hz
  have hs : active x ⊆ {i} := by
    intro l hl
    apply mem_singleton.mpr
    by_contra hn
    exact (mem_active.mp hl).not_ge ((h.2.2 l hn).trans hz)
  have := card_le_card hs
  rw [card_singleton] at this
  omega

def PairBound (x : State r) : Prop :=
  ∀ i j, Top x i j → mainTerm x ≤ b (x i) (x j) * C x

/-- Decrementing the second coordinate. A tie can cause the second
place to pass to another coordinate, which only improves the bound. -/
lemma Top.down_second (h : Top x i j) (hj : 0 < x j) (ih : PairBound (down x j)) :
    mainTerm (down x j) ≤ b (x i) (x j-1)*C (down x j) := by
  have hs : j ∈ univ.erase i := mem_erase.mpr ⟨h.1.symm,mem_univ _⟩
  obtain ⟨l,hl,hmax⟩ := exists_max_image (univ.erase i) (down x j) ⟨j,hs⟩
  have hli := (mem_erase.mp hl).1
  have hl₁ := hmax j hs
  rw [down_self] at hl₁
  have hl₂ : down x j l ≤ x j := (down_le _ _ _).trans (h.2.2 l hli)
  have hh : Top (down x j) i l := by
    refine ⟨hli.symm,?_,fun m hm => hmax m (mem_erase.mpr ⟨hm,mem_univ _⟩)⟩
    rw [down_ne h.1]
    exact hl₂.trans h.2.1
  apply (ih i l hh).trans
  rw [down_ne h.1]
  apply mul_le_mul_of_nonneg_right _ (C_pos _).le
  rcases (by omega : down x j l = x j-1 ∨ down x j l = x j) with he|he
  · rw [he]
  rw [he]
  exact b_second h.2.1 hj

lemma Top.down_first (h : Top x i j) (hi : 0 < x i) (ih : PairBound (down x i)) :
    mainTerm (down x i) ≤ b (x i-1) (x j)*C (down x i) := by
  rcases eq_or_lt_of_le h.2.1 with he|he
  · have hh : Top x j i := ⟨h.1.symm,he.ge,fun l _ => h.max l⟩
    rw [b_comm]
    exact hh.down_second hi ih
  have hh : Top (down x i) i j := by
    refine ⟨h.1,?_,fun l hl => ?_⟩
    · rw [down_ne h.1.symm,down_self]
      omega
    rw [down_ne h.1.symm,down_ne hl]
    exact h.2.2 l hl
  simpa only [down_self,down_ne h.1.symm] using ih i j hh

lemma Top.down_other (h : Top x i j) {l : Fin r} (hli : l ≠ i) (hlj : l ≠ j)
    (ih : PairBound (down x l)) :
    mainTerm (down x l) ≤ b (x i) (x j)*C (down x l) := by
  have hh : Top (down x l) i j := by
    refine ⟨h.1,?_,fun m hm => ?_⟩
    · rw [down_ne hli.symm,down_ne hlj.symm]
      exact h.2.1
    rw [down_ne hlj.symm]
    exact (down_le _ _ _).trans (h.2.2 m hm)
  simpa only [down_ne hli.symm,down_ne hlj.symm] using ih i j hh

end Early.Ramsey
