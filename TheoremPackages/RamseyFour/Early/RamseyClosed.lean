import Early.RamseyPaths

/-! Main term. Group the paths of Theorem 3.4 by the final surviving
coordinate. Their contribution in excess of the constant 2 is a
hockey-stick sum. We verify its closed form by the same downward
recursion, to simplify the asymptotics of Corollary 3.6. -/
noncomputable section
open Finset
namespace Early.Ramsey
variable {r : ℕ} {x : State r} {i j : Fin r}

def share (x : State r) (i : Fin r) := (x i:ℝ)/((size x:ℝ)-x i+1)
def ratio (x : State r) := 2 + ∑ i, share x i

lemma coord_le (x : State r) (i : Fin r) : x i ≤ size x :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma coord_lt (ha : 2 ≤ (active x).card) (i : Fin r) : x i < size x := by
  obtain ⟨j,hj,hne⟩ : ∃ j ∈ active x, j ≠ i := by
    by_contra! h
    have hu : active x ⊆ {i} := fun j hj => mem_singleton.mpr (h j hj)
    have hl := card_le_card hu
    rw [card_singleton] at hl
    omega
  have h₁ := mem_active.mp hj
  have h₂ : x j ≤ ∑ l ∈ univ.erase i, x l :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne,mem_univ _⟩)
  rw [size,← add_sum_erase _ _ (mem_univ i)]
  omega

lemma sum_coord (x : State r) : (∑ i ∈ active x, (x i:ℝ)) = (size x:ℝ) := by
  rw [← Nat.cast_sum,sum_active]

lemma share_step (ha : 2 ≤ (active x).card) (j : Fin r) :
    ∑ i ∈ active x, (share (down x i) j * C (down x i)) = share x j * C x := by
  by_cases hj : j ∈ active x
  · have hj0 : 0 < (x j:ℝ) := by exact_mod_cast mem_active.mp hj
    have h₁ : (x j:ℝ) < size x := by exact_mod_cast coord_lt ha j
    have hn := hj0.trans h₁
    have hu : 0 < (size x:ℝ)-x j := by linarith
    have he : (∑ i ∈ (active x).erase j, (x i:ℝ)) = (size x:ℝ)-x j :=
      eq_sub_of_add_eq ((sum_erase_add _ _ hj).trans (sum_coord _))
    have hdiag : share (down x j) j = ((x j:ℝ)-1)/((size x:ℝ)-x j+1) := by
      have hs := size_down hj
      rw [share,down_self,Nat.cast_sub (mem_active.mp hj),Nat.cast_one,← hs,Nat.cast_add,
        Nat.cast_one]
      ring_nf
    let b := (x j:ℝ)/((size x:ℝ)-x j) / (size x:ℝ) * C x
    have hoff (i : Fin r) (hi : i ∈ (active x).erase j) :
        share (down x i) j * C (down x i) = (x i:ℝ)*b := by
      obtain ⟨hij,hi⟩ := mem_erase.mp hi
      have hs : (size (down x i):ℝ) + 1 = size x := by exact_mod_cast size_down hi
      have hh : (size (down x i):ℝ) - x j + 1 = (size x:ℝ)-x j := by linarith
      rw [share,down_ne (Ne.symm hij),hh,C_down hi]
      unfold b
      ring
    rw [← add_sum_erase _ _ hj,sum_congr rfl hoff,← sum_mul,he,hdiag,C_down hj,share]
    unfold b
    field_simp
    ring
  have hz : x j = 0 := by simpa using hj
  have hd (i : Fin r) (hi : i ∈ active x) : share (down x i) j * C (down x i) = 0 := by
    have hne : j ≠ i := by intro h; subst j; contradiction
    simp [share,hne,hz]
  rw [sum_eq_zero hd]
  simp [share,hz]

lemma sum_shares (x : State r) : ∑ i, share x i = ∑ i ∈ active x, share x i := by
  refine (sum_subset (subset_univ _) ?_).symm
  intro i _ hi
  simp [share,show x i = 0 by simpa using hi]

lemma main_closed (x : State r) : mainTerm x = ratio x * C x := by
  induction x using state_induction with
  | step x ih =>
    by_cases h : 2 ≤ (active x).card
    · have hne : (active x).Nonempty := card_pos.mp (by omega)
      rw [main_step h,sum_congr rfl ih]
      unfold ratio
      simp only [add_mul,sum_mul,sum_add_distrib]
      rw [← mul_sum,proposition_2_5 hne,sum_comm]
      exact congrArg (_+·) (sum_congr rfl (fun j _ => share_step h j))
    rw [main_small (by omega),ratio,sum_shares]
    rcases (show (active x).card = 0 ∨ (active x).card = 1 by omega) with hz|hs
    · rw [eq_zero_of_active_empty hz]
      simp [size,active]
    obtain ⟨i,hi⟩ := card_eq_one.mp hs
    rw [C_single hi,hi,sum_singleton,share,size_single hi]
    ring_nf

lemma lower_main (ha : 0 < (active x).card) : 3 * C x ≤ mainTerm x := by
  have hx : 0 < (size x:ℝ) := by
    obtain ⟨i,hi⟩ := card_pos.mp ha
    exact_mod_cast (mem_active.mp hi).trans_le (coord_le _ _)
  have h (i) (hi : i ∈ active x) : (x i:ℝ)/size x ≤ share x i := by
    have h₁ : (1:ℝ) ≤ x i := by exact_mod_cast (show 1 ≤ x i from mem_active.mp hi)
    have h₂ : (x i:ℝ) ≤ size x := by exact_mod_cast coord_le x i
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hs := sum_le_sum h
  rw [← sum_div,sum_coord,div_self hx.ne'] at hs
  rw [main_closed,ratio,sum_shares]
  exact mul_le_mul_of_nonneg_right (by linarith) (C_pos _).le

end Early.Ramsey
