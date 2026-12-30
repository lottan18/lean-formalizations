import Early.SumProductRoot

/-! Lemma 2.4 for positive rational ratio and a three-term version
of the same rational-root argument. For a sum of three powers the
least exponent has multiplicity at most two unless all three
exponents agree. The latter case is disposed of by order. -/
namespace Early.SumProduct

variable {r : ℚ} {a b c d e f : ℕ}

theorem power_strict (hr : 1 < r) : StrictMono (fun i : ℕ => r^i) :=
  pow_right_strictMono₀ hr

private theorem pair_min_le (hr : 1 < r) (hcd : c ≤ d)
    (he : r^a+r^b = r^c+r^d) : c ≤ a := by
  by_contra! hl
  have h : a < b := by
    by_contra! h
    have ha : r^a < r^c := power_strict hr hl
    have hb : r^b < r^d := power_strict hr ((h.trans_lt hl).trans_le hcd)
    linarith
  have ht := ((higher_pow r hl).add (higher_pow r (hl.trans_le hcd))).sub (higher_pow r h)
  rw [←he,add_sub_cancel_right] at ht
  exact no_one hr ht

theorem pair_unique (hr : 1 < r) (hab : a ≤ b) (hcd : c ≤ d)
    (he : r^a+r^b = r^c+r^d) : a=c ∧ b=d := by
  have h := (pair_min_le hr hab he.symm).antisymm (pair_min_le hr hcd he)
  subst c
  exact ⟨rfl,(power_strict hr).injective (add_left_cancel he)⟩

theorem pair_perm (hr : 1 < r) (he : r^a+r^b = r^c+r^d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases le_total a b with hab|hab <;> rcases le_total c d with hcd|hcd
  · exact Or.inl (pair_unique hr hab hcd he)
  · exact Or.inr (pair_unique hr hab hcd (by linarith))
  · obtain ⟨h₁,h₂⟩ := pair_unique hr hab hcd (by linarith)
    exact Or.inr ⟨h₂,h₁⟩
  · obtain ⟨h₁,h₂⟩ := pair_unique hr hab hcd (by linarith)
    exact Or.inl ⟨h₂,h₁⟩

private theorem triple_min_le (hr : 1 < r) (hn : r ≠ 2)
    (ha : a ≤ b) (hb : b ≤ c) (hd : d ≤ e) (hf : d ≤ f)
    (he : r^a+r^b+r^c = r^d+r^e+r^f) : d ≤ a := by
  by_contra! hl
  have hc : a < c := by
    by_contra! h
    have h₁ : r^a < r^d := power_strict hr hl
    have h₂ : r^b < r^e := power_strict hr (by omega)
    have h₃ : r^c < r^f := power_strict hr (by omega)
    linarith
  have ht := (((higher_pow r hl).add (higher_pow r (hl.trans_le hd))).add
    (higher_pow r (hl.trans_le hf))).sub (higher_pow r hc)
  rw [←he,add_sub_cancel_right] at ht
  rcases ha.eq_or_lt with rfl|hab
  · rw [←two_mul] at ht
    exact no_two hr hn ht
  · have hu := ht.sub (higher_pow r hab)
    rw [add_sub_cancel_right] at hu
    exact no_one hr hu

private theorem triple_ordered (hr : 1 < r) (hn : r ≠ 2) (ha : a ≤ b) (hb : b ≤ c)
    (hd : d ≤ e) (hf : e ≤ f) (he : r^a+r^b+r^c = r^d+r^e+r^f) :
    a=d ∧ b=e ∧ c=f := by
  have h := le_antisymm (triple_min_le hr hn hd hf ha (ha.trans hb) he.symm)
    (triple_min_le hr hn ha hb hd (hd.trans hf) he)
  subst d
  exact ⟨rfl,pair_unique hr hb hf (by linarith)⟩

private theorem order_three (r : ℚ) (a b c : ℕ) :
    ∃ i j k, i ≤ j ∧ j ≤ k ∧ r^a+r^b+r^c = r^i+r^j+r^k ∧
      (i=a ∨ i=b ∨ i=c) ∧ (j=a ∨ j=b ∨ j=c) ∧ (k=a ∨ k=b ∨ k=c) ∧
      (a=i ∨ a=j ∨ a=k) := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact ⟨a,b,c,by simp [hab,hbc]⟩
    · by_cases hac : a ≤ c
      · exact ⟨a,c,b,by simp [hac,le_of_not_ge hbc,add_assoc,add_comm,add_left_comm]⟩
      · exact ⟨c,a,b,by simp [hab,le_of_not_ge hac,add_assoc,add_comm,add_left_comm]⟩
  · by_cases hac : a ≤ c
    · exact ⟨b,a,c,by simp [le_of_not_ge hab,hac,add_assoc,add_comm]⟩
    · by_cases hbc : b ≤ c
      · exact ⟨b,c,a,by simp [hbc,le_of_not_ge hac,add_assoc,add_comm]⟩
      · exact ⟨c,b,a,by simp [le_of_not_ge hbc,le_of_not_ge hab,add_assoc,add_comm]⟩

theorem triple_match (hr : 1 < r) (hn : r ≠ 2) (he : r^a+r^b+r^c = r^d+r^e+r^f) :
    a=d ∨ a=e ∨ a=f := by
  obtain ⟨i,j,k,hij,hjk,h₁,_,_,_,ha⟩ := order_three r a b c
  obtain ⟨l,m,n,hlm,hmn,h₂,hl,hm,hn',_⟩ := order_three r d e f
  obtain ⟨rfl,rfl,rfl⟩ := triple_ordered hr hn hij hjk hlm hmn (h₁.symm.trans (he.trans h₂))
  rcases ha with rfl|rfl|rfl <;> assumption

theorem triple_max (hr : 1 < r) (hn : r ≠ 2) (hb : b ≤ a) (hc : c ≤ a)
    (he : e ≤ d) (hf : f ≤ d) (h : r^a+r^b+r^c = r^d+r^e+r^f) : a=d := by
  have := triple_match hr hn h
  have := triple_match hr hn h.symm
  omega

end Early.SumProduct
