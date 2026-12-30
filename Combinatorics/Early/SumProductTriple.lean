import Early.SumProductCarry

/-! A single rational-root comparison for the exceptional and
nonexceptional cases in parts (i) and (ii) of Lemma 3.5. -/
namespace Early.SumProduct

variable {r : ℚ} {a b c d e f : ℤ}

private theorem least_carry (hr : 1 < |r|) (hn : |r|≠2)
    (hab : a≤b) (hac : a≤c) (hd : a<d) (he : a<e) (hf : a<f)
    (h : r^a+r^b+r^c=r^d+r^e+r^f) :
    a=b ∧ b=c ∧ Carry r a d e f := by
  have h₀ := signed_ne hr
  have ht := ((above_pow h₀ hd).add (above_pow h₀ he)).add (above_pow h₀ hf)
  rw [←h] at ht
  rcases hac.eq_or_lt with rfl|hac
  · rcases hab.eq_or_lt with rfl|hab
    · exact ⟨rfl,rfl,carry hr hn hd he hf h.symm⟩
    · have hu := ht.sub (above_pow h₀ hab)
      rw [show r^a+r^b+r^a-r^b=2*r^a by ring] at hu
      exact (hu.no_two hr hn).elim
  · have hu := ht.sub (above_pow h₀ hac)
    rw [add_sub_cancel_right] at hu
    rcases hab.eq_or_lt with rfl|hab
    · rw [←two_mul] at hu
      exact (hu.no_two hr hn).elim
    · have hv := hu.sub (above_pow h₀ hab)
      rw [add_sub_cancel_right] at hv
      exact (hv.no_one hr).elim

private theorem min_carry (hr : 1 < |r|) (hn : |r|≠2)
    (h : r^a+r^b+r^c=r^d+r^e+r^f)
    (hl : min a (min b c)<min d (min e f)) : a=b ∧ b=c ∧ Carry r a d e f := by
  rcases show (a≤b ∧ a≤c) ∨ (b≤a ∧ b≤c) ∨ (c≤a ∧ c≤b) by omega with
    ⟨hab,hac⟩|⟨hba,hbc⟩|⟨hca,hcb⟩
  · exact least_carry hr hn hab hac (by omega) (by omega) (by omega) h
  · obtain ⟨hba',hac',ht⟩ := least_carry hr hn hba hbc
      (show b<d by omega) (show b<e by omega) (show b<f by omega) (by linarith)
    exact ⟨hba'.symm,hba'.trans hac',hba' ▸ ht⟩
  · obtain ⟨hca',hab',ht⟩ := least_carry hr hn hca hcb
      (show c<d by omega) (show c<e by omega) (show c<f by omega) (by linarith)
    exact ⟨hab',(hca'.trans hab').symm,hca' ▸ ht⟩

theorem triple_cases (hr : 1 < |r|) (hn : |r|≠2)
    (h : r^a+r^b+r^c=r^d+r^e+r^f) :
    (a=d ∨ a=e ∨ a=f) ∨ (a=b ∧ b=c ∧ Carry r a d e f) ∨
      (d=e ∧ e=f ∧ Carry r d a b c) := by
  rcases lt_trichotomy (min a (min b c)) (min d (min e f)) with hl|hl|hl
  · exact Or.inr (Or.inl (min_carry hr hn h hl))
  · left
    by_contra h'
    have h₂ : b=d ∨ b=e ∨ b=f ∨ c=d ∨ c=e ∨ c=f := by omega
    rcases h₂ with rfl|rfl|rfl|rfl|rfl|rfl
    · have := signed_pair hr (ne_neg_two hn) (show r^a+r^c=r^e+r^f by linarith)
      omega
    · have := signed_pair hr (ne_neg_two hn) (show r^a+r^c=r^d+r^f by linarith)
      omega
    · have := signed_pair hr (ne_neg_two hn) (show r^a+r^c=r^d+r^e by linarith)
      omega
    · have := signed_pair hr (ne_neg_two hn) (show r^a+r^b=r^e+r^f by linarith)
      omega
    · have := signed_pair hr (ne_neg_two hn) (show r^a+r^b=r^d+r^f by linarith)
      omega
    · have := signed_pair hr (ne_neg_two hn) (show r^a+r^b=r^d+r^e by linarith)
      omega
  · exact Or.inr (Or.inr (min_carry hr hn h.symm hl))

end Early.SumProduct
