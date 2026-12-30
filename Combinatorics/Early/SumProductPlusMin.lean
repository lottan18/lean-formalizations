import Early.SumProductTypeII

/-! Lowest powers in equation (3). If the constant term is 4
and both remaining factors are nonconstant, the leading
coefficient is 1. Apply the same divisibility test to the reciprocal. -/
namespace Early.SumProduct

variable {r : ℚ} {a b c d s t : ℤ}

private theorem integer_large (hr : 1 < |r|) (hn : |r|≠2) (h : (r⁻¹).num.natAbs ≤ 1) :
    3 ≤ |r| := by
  have hu := signed_num_big hr hn
  have ht := Rat.num_ne_zero.mpr (signed_ne hr)
  have hd := r.den_pos
  rw [Rat.num_inv] at h
  rcases ht.lt_or_gt with hs|hs
  · rw [Int.sign_eq_neg_one_of_neg hs,neg_one_mul,Int.natAbs_neg,Int.natAbs_natCast] at h
    rw [←(r.den_eq_one_iff.mp (by omega)),abs_of_neg (by exact_mod_cast hs : (r.num:ℚ)<0)]
    exact_mod_cast (show (3:ℤ) ≤ -r.num by omega)
  · rw [Int.sign_eq_one_of_pos hs,one_mul,Int.natAbs_natCast] at h
    rw [←(r.den_eq_one_iff.mp (by omega)),abs_of_pos (by exact_mod_cast hs : (0:ℚ)<r.num)]
    exact_mod_cast (show (3:ℤ) ≤ r.num by omega)

private theorem monic_four (hr : 1 < |r|) (hn : |r|≠2)
    (hs : 0<s) (ha : 0<a) (hb : 0<b)
    (he : (1+r^a)*(1+r^b)*r^s=4) : False := by
  have h := signed_ne hr
  have hi := inv_ne_zero h
  let j := -(s+a+b)
  have ht := above_pow hi (show j<0 by unfold j; omega)
  have hu := ((((ht.add ht).add ht).add ht).sub
    (above_pow hi (show j< -s by unfold j; omega))).sub
      (above_pow hi (show j< -(s+a) by unfold j; omega))
  have hv := hu.sub (above_pow hi (show j< -(s+b) by unfold j; omega))
  have hd : (r⁻¹).num.natAbs ≤ 1 := by
    apply Above.unit (a:=j) hi
    have he' : (r⁻¹)^j = (r⁻¹)^(0:ℤ)+(r⁻¹)^(0:ℤ)+(r⁻¹)^(0:ℤ)+(r⁻¹)^(0:ℤ)
        - (r⁻¹)^(-s) - (r⁻¹)^(-(s+a)) - (r⁻¹)^(-(s+b)) := by
      simp only [j,zpow_zero,inv_zpow,zpow_neg,inv_inv,zpow_add₀ h]
      linarith
    rwa [he']
  have h₃ := integer_large hr hn hd
  have large (i : ℤ) (hp : 0<i) : 3≤|r^i| := by
    rw [abs_zpow_eq]
    have := zpow_right_strictMono₀ hr |>.monotone (show 1≤i by omega)
    simpa only [zpow_one] using le_trans (by simpa only [zpow_one] using h₃ : 3≤|r|^(1:ℤ)) this
  have large' (i : ℤ) (hp : 0<i) : 2≤|1+r^i| := by
    have ht := abs_sub_abs_le_abs_sub (r^i) (-1)
    rw [abs_neg,abs_one,sub_neg_eq_add,add_comm (r^i)] at ht
    linarith [large i hp]
  have hc := mul_le_mul (large' a ha) (large' b hb) (by norm_num) (abs_nonneg _)
  have hc' := mul_le_mul hc (large s hs) (by norm_num) (by positivity)
  rw [←abs_mul,←abs_mul,he] at hc'
  norm_num at hc'


private theorem no_const_two (hr : 1 < |r|) (hn : |r|≠2)
    (ha : 0<a) (ht : Above r 0 ((1+r^a)*2)) : False := by
  have hx := above_pow (signed_ne hr) ha
  have hu := (ht.sub hx).sub hx
  rw [show (1+r^a)*2-r^a-r^a=2*r^(0:ℤ) by rw [zpow_zero]; ring] at hu
  exact hu.no_two hr hn

private theorem no_const_four (hr : 1 < |r|) (hn : |r|≠2)
    (hs : 0<s) (ha : 0≤a) (hb : 0≤b)
    (he : (1+r^a)*(1+r^b)*r^s=4) : False := by
  have h₀ := signed_ne hr
  have hu (i : ℤ) (hi : 0≤i) : Above r 0 ((1+r^i)*r^s) := by
    have hx := (above_pow h₀ hs).add (above_pow h₀ (show 0<i+s by omega))
    rw [zpow_add₀ h₀] at hx
    rw [add_mul,one_mul]
    exact hx
  rcases ha.eq_or_lt with ha|ha
  · have ht := hu b hb
    rw [←ha,zpow_zero] at he
    rw [show (1+r^b)*r^s=2*r^(0:ℤ) by rw [zpow_zero]; linarith] at ht
    exact ht.no_two hr hn
  rcases hb.eq_or_lt with hb|hb
  · have ht := hu a ha.le
    rw [←hb,zpow_zero] at he
    rw [show (1+r^a)*r^s=2*r^(0:ℤ) by rw [zpow_zero]; linarith] at ht
    exact ht.no_two hr hn
  exact monic_four hr hn hs ha hb he

private theorem not_shifted (hr : 1 < |r|) (hn : |r|≠2)
    (hs : 0<s) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (he : (1+r^a)*(1+r^b)=(1+r^c)*(1+r^d)*r^s) : False := by
  have h := signed_ne hr
  have ht : Above r 0 ((1+r^a)*(1+r^b)) := by
    have ht := (((above_pow h hs).add (above_pow h (show 0<c+s by omega))).add
      (above_pow h (show 0<d+s by omega))).add (above_pow h (show 0<c+d+s by omega))
    simp only [zpow_add₀ h] at ht
    rw [he,show (1+r^c)*(1+r^d)*r^s=r^s+r^c*r^s+r^d*r^s+r^c*r^d*r^s by ring]
    exact ht
  rcases ha.eq_or_lt with ha|ha
  · rcases hb.eq_or_lt with hb|hb
    · apply no_const_four hr hn hs hc hd
      rw [←he,←ha,←hb,zpow_zero]; norm_num
    · apply no_const_two hr hn hb
      rw [←ha,zpow_zero,add_comm (1:ℚ) 1,mul_comm,one_add_one_eq_two] at ht
      exact ht
  rcases hb.eq_or_lt with hb|hb
  · apply no_const_two hr hn ha
    rw [←hb,zpow_zero,one_add_one_eq_two] at ht
    exact ht
  have hu := ((ht.sub (above_pow h ha)).sub (above_pow h hb)).sub
    (above_pow h (show 0<a+b by omega))
  rw [zpow_add₀ h,show (1+r^a)*(1+r^b)-r^a-r^b-r^a*r^b=r^(0:ℤ) by rw [zpow_zero]; ring] at hu
  exact hu.no_one hr

theorem plus_index (hr : 1 < |r|) (hn : |r|≠2)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (he : (1+r^a)*(1+r^b)*r^s=(1+r^c)*(1+r^d)*r^t) : s=t := by
  have h := signed_ne hr
  rcases lt_trichotomy s t with hs|hs|hs
  · exfalso
    apply not_shifted hr hn (show 0<t-s by omega) ha hb hc hd
    rw [zpow_sub₀ h,←mul_div_assoc]
    exact (eq_div_iff (zpow_ne_zero _ h)).mpr he
  · exact hs
  · exfalso
    apply not_shifted hr hn (show 0<s-t by omega) hc hd ha hb
    rw [zpow_sub₀ h,←mul_div_assoc]
    exact (eq_div_iff (zpow_ne_zero _ h)).mpr he.symm

end Early.SumProduct
