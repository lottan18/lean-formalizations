import Early.CoverPlan

/-! Correctness of the two pruning bounds. Equal positive row sizes
are interchangeable in this necessary test. The checker visits one
copy of each possible size, independently of the actual row labels. -/
namespace Early.Cover

variable {es : List Event} {C G : List ℕ} {A : Rows} {k : ℕ} {ok : Bool}

theorem Plan.bounds (h : Plan es A C) :
    A.length ≤ C.length ∧ A.sum ≤ supply es := by
  induction h with
  | done => simp [supply]
  | split h ih =>
    simp only [supply,if_true,List.length_append,List.sum_append] at *
    omega
  | skip hm h ih =>
    simp only [supply,if_neg hm]
    omega
  | @use es A C m v t hm ht h ih =>
    simp only [supply,if_neg hm,List.length_cons]
    have hs := (List.perm_cons_erase ht).sum_eq
    rw [List.sum_cons] at hs
    rw [debit] at ih
    split at ih <;> simp only [List.length_cons,List.sum_cons,List.length_erase_of_mem ht] at ih <;>
      omega

theorem Plan.checked (h : Plan es A C) (ht : check G es A k ok) (hb : C.length ≤ k) :
    C.length = k ∧ ok = true ∧ ∀ m ∈ C, m ∈ G := by
  induction h generalizing k ok with
  | done =>
    simp [check] at ht
    simp [ht.1,ht.2]
  | @split es A C h ih =>
    obtain ⟨ha,hs⟩ := (Plan.split h).bounds
    rw [check,if_neg (by simp [not_lt_of_ge (ha.trans hb),not_lt_of_ge hs]),if_pos rfl] at ht
    exact ih ht hb
  | @skip es A C m v hm h ih =>
    obtain ⟨ha,hs⟩ := (Plan.skip (v := v) hm h).bounds
    rw [check,if_neg (by simp [not_lt_of_ge (ha.trans hb),not_lt_of_ge hs]),if_neg hm] at ht
    exact ih (Bool.and_eq_true_iff.mp ht).1 hb
  | @use es A C m v t hm hu h ih =>
    obtain ⟨ha,hs⟩ := (Plan.use hm hu h).bounds
    rw [check,if_neg (by simp [not_lt_of_ge (ha.trans hb),not_lt_of_ge hs]),if_neg hm] at ht
    rw [List.length_cons] at hb
    have hu' := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).2).resolve_left
      (by simp [show k ≠ 0 by omega])
    obtain ⟨h₁,h₂,h₃⟩ := ih (List.all_eq_true.mp hu' t (List.mem_eraseDups.mpr hu)) (by omega)
    obtain ⟨ho,hg⟩ := Bool.and_eq_true_iff.mp h₂
    exact ⟨by simp; omega,ho,by simpa using And.intro (List.contains_iff_mem.mp hg) h₃⟩

end Early.Cover
