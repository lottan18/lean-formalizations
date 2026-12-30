import Early.SumProductPlusMin

/-! Lemma 3.5(i). After the lowest powers agree, the three-power
comparison leaves only the identity (1−3)²=(1+1)². -/
namespace Early.SumProduct

variable {r : ℚ} {a b c d e f : ℤ}

private theorem unequal_plus (hr : 1 < |r|) (hn : |r|≠2)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (ht : c+d<a+b)
    (he : (1+r^a)*(1+r^b)=(1+r^c)*(1+r^d)) :
    r= -3 ∧ a=1 ∧ b=1 ∧ c=0 ∧ d=0 := by
  have h : r^(a+b)+r^a+r^b=r^(c+d)+r^c+r^d := by
    rw [zpow_add₀ (signed_ne hr),zpow_add₀ (signed_ne hr)]
    linarith
  rcases triple_cases hr hn h with h'|⟨ha',hb',_⟩|⟨hc',hd',he'⟩
  · omega
  · omega
  · unfold Carry at he'
    obtain ⟨_,_,_,_,_,_,⟨hr',_⟩|⟨hr',_⟩⟩ := he'
    · exact ⟨hr',by omega⟩
    · omega

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z R : K}

theorem TypeI.nontrivial (hr : 1 < |R|) (hz : z ∉ orbit 1 R)
    (h : TypeI R z a b c) : a ≠ b-c := by
  intro he
  have h₀ := signed_ne hr
  have ht : R^a+1 ≠ 0 := by simpa using signed_sum_ne hr a 0
  apply off_orbit h₀ hz 0 c
  rw [zpow_zero]
  apply mul_left_cancel₀ ht
  rw [mul_one,←mul_assoc,add_mul,←zpow_add₀ h₀,show a+c=b by omega,one_mul]
  exact h.2.2

theorem TypeI.exception (h : TypeI (r:K) z a b c)
    (hr : r= -3) (ha : a=1) (hb : b-c=0) : ExI r z := by
  refine ⟨hr,-c,?_⟩
  have ht := h.2.2
  have h₀ : (r:K) ≠ 0 := by rw [hr]; norm_num
  rw [ha,zpow_one,show b=c by omega] at ht
  rw [zpow_neg,←div_eq_mul_inv]
  apply (eq_div_iff (zpow_ne_zero _ h₀)).mpr
  have hv : (r:K) = -3 := by rw [hr]; norm_num
  linarith

theorem lemma_3_5_i (hr : 1 < |r|) (hn : |r|≠2)
    (hz : z ∉ orbit 1 (r:K)) (hx : ¬ ExI r z) : AtMostOne (TypeI (r:K) z) := by
  intro a b c d e f h₁ h₂
  have h₀ := signed_ne (signed_cast (K:=K) hr)
  have factor (i j : ℤ) : (1+(r:K)^(i-j))*(r:K)^j=(r:K)^i+(r:K)^j := by
    rw [add_mul,one_mul,←zpow_add₀ h₀,sub_add_cancel,add_comm]
  have he : (1+r^a)*(1+r^(e-f))*r^f=(1+r^d)*(1+r^(b-c))*r^c := by
    apply Rat.cast_injective (α:=K)
    push_cast
    rw [mul_assoc,mul_assoc (1+(r:K)^d),factor,factor]
    linear_combination ((r:K)^e+(r:K)^f)*h₁.2.2 - ((r:K)^b+(r:K)^c)*h₂.2.2
  have ha := h₁.1
  have hb : 0≤b-c := sub_nonneg.mpr h₁.2.1
  have hd := h₂.1
  have hf : 0≤e-f := sub_nonneg.mpr h₂.2.1
  have hc := plus_index hr hn ha hf hd hb he
  subst f
  have hp := mul_right_cancel₀ (zpow_ne_zero _ (signed_ne hr)) he
  rcases lt_trichotomy (a+(e-c)) (d+(b-c)) with ht|ht|ht
  · obtain ⟨h,h',_,_,h''⟩ := unequal_plus hr hn hd hb ha hf ht hp.symm
    exact (hx (h₂.exception h h' h'')).elim
  · have h : r^a+r^(e-c)=r^d+r^(b-c) := by
      have hu : r^a*r^(e-c)=r^d*r^(b-c) := by
        rw [←zpow_add₀ (signed_ne hr),←zpow_add₀ (signed_ne hr),ht]
      linarith
    have := signed_pair hr (ne_neg_two hn) h
    have := h₁.nontrivial (signed_cast hr) hz
    omega
  · obtain ⟨h,h',_,_,h''⟩ := unequal_plus hr hn ha hf hd hb ht hp
    exact (hx (h₁.exception h h' h'')).elim

end Early.SumProduct
