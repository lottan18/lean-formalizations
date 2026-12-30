import Early.SumProductSidon

/-! Signed rational ratios and Laurent exponents in Lemmas 2.4 and
3.5. As before, the rational root argument simply tests divisibility
of the lowest nonzero coefficient after normalization. -/
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {R : K} {r x y : ℚ} {a b : ℤ}

theorem abs_zpow_eq (R : K) (a : ℤ) : |R^a| = |R|^a := by
  cases a with
  | ofNat n => simp [abs_pow]
  | negSucc n => simp only [zpow_negSucc,abs_inv,abs_pow]

theorem signed_ne (hr : 1 < |R|) : R ≠ 0 := by
  rintro rfl
  norm_num at hr

theorem signed_inj (hr : 1 < |R|) {i j : ℤ} (h : R^i=R^j) : i=j := by
  apply (zpow_right_strictMono₀ hr).injective
  change |R|^i=|R|^j
  rw [←abs_zpow_eq,←abs_zpow_eq,h]

theorem signed_sum_ne (hr : 1 < |R|) (i j : ℤ) : R^i+R^j ≠ 0 := by
  intro h
  have he : |R|^i=|R|^j := by
    rw [←abs_zpow_eq,←abs_zpow_eq,eq_neg_of_add_eq_zero_left h,abs_neg]
  have hi : i=j := (zpow_right_strictMono₀ hr).injective he
  subst j
  exact zpow_ne_zero i (signed_ne hr) (by linarith)

theorem signed_num (hr : 1 < |r|) : r.den < r.num.natAbs := by
  have hd : 0 < (r.den:ℚ) := by exact_mod_cast r.den_pos
  have h : (r.den:ℚ) < |(r.num:ℚ)| := by
    rw [←r.mul_den_eq_num,abs_mul,abs_of_pos hd]
    simpa using mul_lt_mul_of_pos_right hr hd
  rcases lt_or_ge r.num 0 with hn|hn
  · rw [abs_of_neg (by exact_mod_cast hn : (r.num:ℚ)<0)] at h
    have : (r.den:ℤ) < -r.num := by exact_mod_cast h
    omega
  · rw [abs_of_nonneg (by exact_mod_cast hn : (0:ℚ)≤r.num)] at h
    have : (r.den:ℤ) < r.num := by exact_mod_cast h
    omega

theorem signed_num_big (hr : 1 < |r|) (hn : |r| ≠ 2) : 2 < r.num.natAbs := by
  have ht := signed_num hr
  have hd := r.den_pos
  by_contra hl
  have he : r.den=1 := by omega
  apply hn
  have h : r.num=2 ∨ r.num= -2 := by omega
  rw [←(r.den_eq_one_iff.mp he)]
  rcases h with h|h <;> rw [h] <;> norm_num

def Above (r : ℚ) (a : ℤ) (x : ℚ) := Higher r 0 (x/r^a)

theorem Above.add (hx : Above r a x) (hy : Above r a y) : Above r a (x+y) := by
  unfold Above
  rw [add_div]
  exact Higher.add hx hy

theorem Above.sub (hx : Above r a x) (hy : Above r a y) : Above r a (x-y) := by
  unfold Above
  rw [sub_div]
  exact Higher.sub hx hy

theorem above_pow (hr : r ≠ 0) (h : a < b) : Above r a (r^b) := by
  unfold Above
  rw [←zpow_sub₀ hr,←Int.toNat_of_nonneg (show 0 ≤ b-a by omega),zpow_natCast]
  exact higher_pow r (by omega)

theorem Above.divides (hr : r ≠ 0) {m : ℤ} (h : Above r a ((m:ℚ)*r^a)) :
    r.num.natAbs ∣ m.natAbs := by
  unfold Above at h
  rw [mul_div_cancel_right₀ _ (zpow_ne_zero a hr)] at h
  apply Higher.divides (r := r) (a := 0) _ hr
  simpa using h

theorem Above.unit (hr : r ≠ 0) (h : Above r a (r^a)) : r.num.natAbs ≤ 1 := by
  have ht : Above r a (((1:ℤ):ℚ)*r^a) := by simpa using h
  exact Nat.le_of_dvd (by decide : 0 < (1:ℤ).natAbs) (ht.divides hr)

theorem Above.no_one (hr : 1 < |r|) (h : Above r a (r^a)) : False := by
  have := h.unit (signed_ne hr)
  have := signed_num hr
  have := r.den_pos
  omega

theorem Above.no_two (hr : 1 < |r|) (hn : |r|≠2) (h : Above r a (2*r^a)) : False := by
  have ht : Above r a (((2:ℤ):ℚ)*r^a) := by simpa using h
  exact (signed_num_big hr hn).not_ge
    (Nat.le_of_dvd (by decide : 0 < (2:ℤ).natAbs) (ht.divides (signed_ne hr)))

end Early.SumProduct
