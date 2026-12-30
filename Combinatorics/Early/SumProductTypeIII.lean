import Early.SumProductMinus

/-! Lemma 3.5(iii), with both signs of the orbit excluded.
The negative orbit corresponds to the zero sum in Corollary 3.6. -/
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {R z : K} {r : ℚ} {a b c d e f : ℤ}

theorem diff_ne (hr : 1 < |R|) (ha : 0<a) : R^a-1 ≠ 0 := by
  intro ht
  have := signed_inj hr (show R^a=R^(0:ℤ) by rw [zpow_zero]; linarith)
  omega

theorem TypeIII.ne (hr : 1 < |R|) (h : TypeIII R z a b c) : b ≠ c := by
  rintro rfl
  exact diff_ne hr h.1 (by simpa using h.2)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem TypeIII.swap (h : TypeIII R z a b c) : TypeIII R (-z) a c b := by
  exact ⟨h.1,by rw [h.2,←neg_sub (R^b) (R^c),neg_mul_neg]⟩

theorem TypeIII.gap (hr : 1 < |R|) (hz : z ∉ orbit 1 R)
    (h : TypeIII R z a b c) : a ≠ b-c := by
  intro he
  have h₀ := signed_ne hr
  apply off_orbit h₀ hz 0 c
  rw [zpow_zero]
  apply mul_left_cancel₀ (diff_ne hr h.1)
  rw [mul_one,←mul_assoc,sub_mul,←zpow_add₀ h₀,show a+c=b by omega,one_mul]
  exact h.2

private theorem cast_diff (hr : 1 < |r|) (a b c : ℤ) :
    (diffProd r a (b-c) c : ℚ) = (r^a-1)*(r^b-r^c) := by
  have h := signed_ne hr
  rw [diffProd,mul_assoc,sub_mul (r^(b-c)),←zpow_add₀ h,sub_add_cancel,one_mul]

private theorem typeIII_ordered (hr : 1 < |r|) (hn : r ≠ -2)
    (hz : z ∉ orbit 1 (r:K)) (h₁ : TypeIII (r:K) z a b c) (h₂ : TypeIII (r:K) z d e f)
    (hbc : c<b) (hef : f<e) : a=d ∧ b=e ∧ c=f := by
  have he : diffProd r a (e-f) f = diffProd r d (b-c) c := by
    rw [cast_diff hr,cast_diff hr]
    apply Rat.cast_injective (α:=K)
    push_cast
    rw [h₁.2,h₂.2]
    ring
  have := diff_compare hr hn h₁.1 (sub_pos.mpr hef) h₂.1 (sub_pos.mpr hbc) he
  have := h₁.gap (signed_cast hr) hz
  omega

private theorem typeIII_opposite (hr : 1 < |r|) (hn : r ≠ -2)
    (h₁ : TypeIII (r:K) z a b c) (h₂ : TypeIII (r:K) (-z) d e f)
    (hbc : c<b) (hef : f<e) : False := by
  apply diff_not_neg hr hn h₁.1 (sub_pos.mpr hef) h₂.1 (sub_pos.mpr hbc) (s:=f) (t:=c)
  rw [cast_diff hr,cast_diff hr]
  apply Rat.cast_injective (α:=K)
  push_cast
  rw [h₁.2,h₂.2]
  ring

theorem lemma_3_5_iii (hr : 1 < |r|) (hn : r ≠ -2)
    (hz : z ∉ orbit 1 (r:K)) (hz' : z ∉ orbit (-1) (r:K)) :
    AtMostOne (TypeIII (r:K) z) := by
  intro a b c d e f h₁ h₂
  have h := signed_cast (K:=K) hr
  rcases (h₁.ne h).lt_or_gt with hbc|hbc <;> rcases (h₂.ne h).lt_or_gt with hef|hef
  · have hu : -z ∉ orbit 1 (r:K) := by
      rintro ⟨i,hi⟩
      apply hz'
      exact ⟨i,by rw [neg_mul,←hi,neg_neg]⟩
    have := typeIII_ordered hr hn hu h₁.swap h₂.swap hbc hef
    omega
  · exact (typeIII_opposite hr hn h₂ h₁.swap hef hbc).elim
  · exact (typeIII_opposite hr hn h₁ h₂.swap hbc hef).elim
  · exact typeIII_ordered hr hn hz h₁ h₂ hbc hef

end Early.SumProduct
