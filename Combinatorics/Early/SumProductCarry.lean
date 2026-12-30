import Early.SumProductSignedSidon

/-! Exceptional equalities of three-term sums in Lemma 3.5.
Up to translation and permutation the only two possibilities are
3=(-3)+(-3)+(-3)² and 3=(-3/2)+(-3/2)²+(-3/2)². -/
namespace Early.SumProduct

variable {r : ℚ} {a b c d e f : ℤ}

theorem ne_neg_two (hn : |r| ≠ 2) : r ≠ -2 := by
  rintro rfl
  norm_num at hn

def Carry (r : ℚ) (s a b c : ℤ) :=
  s<a ∧ a≤s+2 ∧ s<b ∧ b≤s+2 ∧ s<c ∧ c≤s+2 ∧
    ((r= -3 ∧ a+b+c=3*s+4) ∨ (r= -3/2 ∧ a+b+c=3*s+5))

private theorem carry_ratio (hr : 1 < |r|) (hn : |r| ≠ 2)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (he : r^a+r^b+r^c=3) :
    r= -3 ∨ r= -3/2 := by
  have h := signed_ne hr
  have ht := ((above_pow h ha).add (above_pow h hb)).add (above_pow h hc)
  rw [he] at ht
  have hu : Above r 0 (((3:ℤ):ℚ)*r^(0:ℤ)) := by simpa using ht
  have h₁ : r.num.natAbs ≤ 3 := Nat.le_of_dvd (by decide : 0 < (3:ℤ).natAbs) (hu.divides h)
  have h₂ := signed_num_big hr hn
  have h₃ := signed_num hr
  have h₄ := r.den_pos
  have hr' : r < 0 := by
    by_contra! hp
    rw [abs_of_nonneg hp] at hr
    have hs (i : ℤ) (hi : 0<i) : 1 < r^i := by
      simpa using zpow_lt_zpow_right₀ hr hi
    linarith [hs a ha,hs b hb,hs c hc]
  have h₅ := Rat.num_neg.mpr hr'
  have h₆ : r.num = -3 := by omega
  have h₇ : r.den=1 ∨ r.den=2 := by omega
  rw [←r.num_div_den,h₆]
  rcases h₇ with h₇|h₇ <;> rw [h₇] <;> norm_num

private theorem carry_one (hr : 1 < |r|) (hn : |r| ≠ 2)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (he : r^a+r^b+r^c=3) :
    a=1 ∨ b=1 ∨ c=1 := by
  by_contra hn'
  have h := signed_ne hr
  have ht := ((above_pow h (show 1<a by omega)).add
    (above_pow h (show 1<b by omega))).add (above_pow h (show 1<c by omega))
  rcases carry_ratio hr hn ha hb hc he with h₁|h₁
  · have hu : Above r 1 (((-1:ℤ):ℚ)*r^(1:ℤ)) := by
      rw [show ((-1:ℤ):ℚ)*r^(1:ℤ) = r^a+r^b+r^c by rw [he,h₁]; decide +kernel]
      exact ht
    have hu' : r.num.natAbs ≤ 1 := Nat.le_of_dvd
      (by decide : 0 < (-1:ℤ).natAbs) (hu.divides h)
    have := signed_num_big hr hn
    omega
  · have hu : Above r 1 (((-2:ℤ):ℚ)*r^(1:ℤ)) := by
      rw [show ((-2:ℤ):ℚ)*r^(1:ℤ) = r^a+r^b+r^c by rw [he,h₁]; decide +kernel]
      exact ht
    exact (signed_num_big hr hn).not_ge (Nat.le_of_dvd
      (by decide : 0 < (-2:ℤ).natAbs) (hu.divides h))

private theorem carry_end (hr : 1 < |r|) (hn : |r| ≠ 2)
    (hb : 0<b) (hc : 0<c) (he : r^(1:ℤ)+r^b+r^c=3) :
    Carry r 0 1 b c := by
  unfold Carry
  rcases carry_ratio hr hn (by decide) hb hc he with h|h
  · have he' : r^b+r^c=r^(1:ℤ)+r^(2:ℤ) := by
      calc
        _ = 3-r^(1:ℤ) := by linarith
        _ = _ := by rw [h]; decide +kernel
    rcases signed_pair hr (ne_neg_two hn) he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [h] <;> decide +kernel
  · have he' : r^b+r^c=r^(2:ℤ)+r^(2:ℤ) := by
      calc
        _ = 3-r^(1:ℤ) := by linarith
        _ = _ := by rw [h]; decide +kernel
    rcases signed_pair hr (ne_neg_two hn) he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [h] <;> decide +kernel

theorem carry (hr : 1 < |r|) (hn : |r| ≠ 2) (ha : d<a) (hb : d<b) (hc : d<c)
    (he : r^a+r^b+r^c=r^d+r^d+r^d) : Carry r d a b c := by
  have h := signed_ne hr
  have ht : r^(a-d)+r^(b-d)+r^(c-d)=3 := by
    rw [zpow_sub₀ h,zpow_sub₀ h,zpow_sub₀ h,←add_div,←add_div,he]
    field_simp
    ring
  have h₁ : 0<a-d := by omega
  have h₂ : 0<b-d := by omega
  have h₃ : 0<c-d := by omega
  have hu : Carry r 0 (a-d) (b-d) (c-d) := by
    rcases carry_one hr hn h₁ h₂ h₃ ht with h'|h'|h'
    · rw [h'] at ht ⊢
      exact carry_end hr hn h₂ h₃ ht
    · rw [h'] at ht ⊢
      have := carry_end hr hn h₁ h₃ (by linarith)
      unfold Carry at *
      grind
    · rw [h'] at ht ⊢
      have := carry_end hr hn h₁ h₂ (by linarith)
      unfold Carry at *
      grind
  unfold Carry at hu ⊢
  grind

end Early.SumProduct
