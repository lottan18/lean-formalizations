import Early.SumProductTypeII

/-! The product comparison in equations (6)–(8) of Lemma 3.5.
The sign is kept until the minimum exponents are known to agree. -/
namespace Early.SumProduct

variable {r : ℚ} {a b c d s t : ℤ}

def diffProd (r : ℚ) (a b s : ℤ) := (r^a-1)*(r^b-1)*r^s

private theorem diff_high (hr : 1 < |r|) (ha : 0<a) (hb : 0<b) (s : ℤ) :
    Above r s (diffProd r a b s-r^s) := by
  have h := signed_ne hr
  have ht := ((above_pow h (show s<a+b+s by omega)).sub
    (above_pow h (show s<a+s by omega))).sub (above_pow h (show s<b+s by omega))
  simp only [zpow_add₀ h] at ht
  rw [diffProd,show (r^a-1)*(r^b-1)*r^s-r^s = r^a*r^b*r^s-r^a*r^s-r^b*r^s by ring]
  exact ht

private theorem diff_index (hr : 1 < |r|) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (he : diffProd r a b s = diffProd r c d t ∨ diffProd r a b s = -diffProd r c d t) :
    t≤s := by
  by_contra! hl
  have h := signed_ne hr
  have ht : Above r s (diffProd r c d t) := by
    have hu := (((above_pow h (show s<c+d+t by omega)).sub
      (above_pow h (show s<c+t by omega))).sub (above_pow h (show s<d+t by omega))).add
        (above_pow h hl)
    simp only [zpow_add₀ h] at hu
    rw [diffProd,show (r^c-1)*(r^d-1)*r^t = r^c*r^d*r^t-r^c*r^t-r^d*r^t+r^t by ring]
    exact hu
  have hv : Above r s (diffProd r a b s) := by
    rcases he with h|h
    · rwa [h]
    · have hz := (ht.sub ht).sub ht
      rwa [sub_self,zero_sub,←h] at hz
  have hu := hv.sub (diff_high hr ha hb s)
  rw [sub_sub_cancel] at hu
  exact hu.no_one hr

private theorem diff_positive (hr : 1 < r) (ha : 0<a) (hb : 0<b) (s : ℤ) :
    0 < diffProd r a b s := by
  have h₁ : 1 < r^a := by simpa using zpow_lt_zpow_right₀ hr ha
  have h₂ : 1 < r^b := by simpa using zpow_lt_zpow_right₀ hr hb
  exact mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂))
    (zpow_pos (by linarith) _)

private theorem pos_two (h : |r|=2) (hn : r≠ -2) : 1<r := by
  have := ((abs_eq (by norm_num : (0:ℚ)≤2)).mp h).resolve_right hn
  linarith

theorem diff_not_neg (hr : 1 < |r|) (hn : r≠ -2)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    diffProd r a b s ≠ -diffProd r c d t := by
  intro he
  by_cases h : |r|=2
  · have hp := pos_two h hn
    linarith [diff_positive hp ha hb s,diff_positive hp hc hd t]
  have h₁ := diff_index hr ha hb hc hd (Or.inr he)
  have h₂ := diff_index hr hc hd ha hb (s:=t) (t:=s) (Or.inr (by linarith))
  have hs := h₂.antisymm h₁
  subst t
  have ht := (diff_high hr ha hb s).add (diff_high hr hc hd s)
  have hu := (ht.sub ht).sub ht
  rw [show diffProd r a b s-r^s+(diffProd r c d s-r^s) = -(2*r^s) by linarith,
    sub_self,zero_sub,neg_neg] at hu
  exact hu.no_two hr h

private theorem diff_min (hr : 1 < |r|) (hn : r≠ -2) (ha : 0<a) (hc : 0<c)
    (hab : a≤b) (hcd : c≤d)
    (he : (r^a-1)*(r^b-1)=(r^c-1)*(r^d-1)) : c≤a := by
  by_contra! hl
  have h := signed_ne hr
  have ht := (((above_pow h (show a<a+b by omega)).add (above_pow h hl)).add
    (above_pow h (show a<d by omega))).sub (above_pow h (show a<c+d by omega))
  rw [show r^(a+b)+r^c+r^d-r^(c+d)=r^a+r^b by rw [zpow_add₀ h,zpow_add₀ h]; linarith] at ht
  rcases hab.eq_or_lt with hab|hab
  · subst b
    by_cases h₂ : |r|=2
    · have hp := pos_two h₂ hn
      have h₀ : 1 < r^a := by simpa using zpow_lt_zpow_right₀ hp ha
      have h₁ := zpow_lt_zpow_right₀ hp hl
      have h₃ := zpow_lt_zpow_right₀ hp (hl.trans_le hcd)
      nlinarith
    · rw [←two_mul] at ht
      exact ht.no_two hr h₂
  · have hu := ht.sub (above_pow h hab)
    rw [add_sub_cancel_right] at hu
    exact hu.no_one hr


private theorem diff_sorted (hr : 1 < |r|) (hn : r≠ -2) (ha : 0<a) (hc : 0<c)
    (hab : a≤b) (hcd : c≤d)
    (he : (r^a-1)*(r^b-1)=(r^c-1)*(r^d-1)) : a=c ∧ b=d := by
  have he' := le_antisymm (diff_min hr hn hc ha hcd hab he.symm)
    (diff_min hr hn ha hc hab hcd he)
  subst c
  have hx : r^a-1 ≠ 0 := by
    intro ht
    have := signed_inj hr (show r^a=r^(0:ℤ) by rw [zpow_zero]; linarith)
    omega
  exact ⟨rfl,signed_inj hr (by linarith [mul_left_cancel₀ hx he])⟩

theorem diff_compare (hr : 1 < |r|) (hn : r≠ -2)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (he : diffProd r a b s = diffProd r c d t) :
    s=t ∧ ((a=c ∧ b=d) ∨ (a=d ∧ b=c)) := by
  have hs := le_antisymm (diff_index hr hc hd ha hb (Or.inl he.symm))
    (diff_index hr ha hb hc hd (Or.inl he))
  subst t
  unfold diffProd at he
  have h := mul_right_cancel₀ (zpow_ne_zero _ (signed_ne hr)) he
  refine ⟨rfl,?_⟩
  rcases le_total a b with hab|hab <;> rcases le_total c d with hcd|hcd
  · exact Or.inl (diff_sorted hr hn ha hc hab hcd h)
  · rw [mul_comm (r^c-1)] at h
    exact Or.inr (diff_sorted hr hn ha hd hab hcd h)
  · rw [mul_comm (r^a-1)] at h
    have := diff_sorted hr hn hb hc hab hcd h
    omega
  · rw [mul_comm (r^a-1),mul_comm (r^c-1)] at h
    have := diff_sorted hr hn hb hd hab hcd h
    omega

end Early.SumProduct
