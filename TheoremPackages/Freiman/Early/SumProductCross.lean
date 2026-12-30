import Early.SumProductPowers

/-! Cross multiplication in Lemma 3.5(i),(iii), positive ratio.
We retain nonnegative indices on the four original terms so that
the common scaling becomes a translation of all four indices.
This avoids a choice of a normalized Laurent polynomial. -/
namespace Early.SumProduct

def Shift (a b c d e f g h : ℕ) := a+f=e+b ∧ a+g=e+c ∧ a+h=e+d

variable {r : ℚ} {a b c d e f g h : ℕ}

private theorem plus_min (hr : 1 < r) (hn : r ≠ 2) (hab : a ≤ b)
    (hcd : c ≤ d) (hef : e ≤ f) (hgh : g ≤ h)
    (he : r^(a+g) + r^(a+h) + r^(b+g) + r^(b+h) =
      r^(e+c) + r^(e+d) + r^(f+c) + r^(f+d)) : e+c ≤ a+g := by
  by_contra! hl
  have hu : Higher r (a+g) (r^(a+g) + r^(a+h) + r^(b+g) + r^(b+h)) := by
    rw [he]
    exact (((higher_pow r hl).add (higher_pow r (by omega))).add
      (higher_pow r (by omega))).add (higher_pow r (by omega))
  rcases hab.eq_or_lt with rfl|hab
  · rcases hgh.eq_or_lt with rfl|hgh
    · have h₁ : r^(a+g) < r^(e+c) := power_strict hr hl
      have h₂ : r^(a+g) < r^(e+d) := power_strict hr (by omega)
      have h₃ : r^(a+g) < r^(f+c) := power_strict hr (by omega)
      have h₄ : r^(a+g) < r^(f+d) := power_strict hr (by omega)
      linarith
    · have hx := higher_pow r (show a+g < a+h by omega)
      have ht := (hu.sub hx).sub hx
      rw [show r^(a+g)+r^(a+h)+r^(a+g)+r^(a+h)-r^(a+h)-r^(a+h) =
        2*r^(a+g) by ring] at ht
      exact no_two hr hn ht
  · have h₁ := higher_pow r (show a+g < b+h by omega)
    have h₂ := higher_pow r (show a+g < b+g by omega)
    have ht := (hu.sub h₁).sub h₂
    rw [add_sub_cancel_right,add_sub_cancel_right] at ht
    rcases hgh.eq_or_lt with rfl|hgh
    · rw [←two_mul] at ht
      exact no_two hr hn ht
    · have hx := ht.sub (higher_pow r (show a+g<a+h by omega))
      rw [add_sub_cancel_right] at hx
      exact no_one hr hx

private theorem minus_min (hr : 1 < r) (hab : a < b) (hcd : c < d)
    (hef : e < f) (hgh : g < h)
    (he : r^(a+g) + r^(b+h) + r^(f+c) + r^(e+d) =
      r^(e+c) + r^(f+d) + r^(b+g) + r^(a+h)) : e+c ≤ a+g := by
  by_contra! hl
  apply no_one hr (a := a+g)
  have ht : Higher r (a+g)
      (r^(e+c) + r^(f+d) + r^(b+g) + r^(a+h) - (r^(b+h)+r^(f+c)+r^(e+d))) :=
    ((((higher_pow r hl).add (higher_pow r (by omega))).add
      (higher_pow r (by omega))).add (higher_pow r (by omega))).sub
        (((higher_pow r (by omega)).add (higher_pow r (by omega))).add (higher_pow r (by omega)))
  rwa [show r^(e+c) + r^(f+d) + r^(b+g) + r^(a+h) - (r^(b+h)+r^(f+c)+r^(e+d)) =
    r^(a+g) by linarith] at ht

private theorem last_pair (hr : 1 < r) (h₁ : a+g=e+c) (h₂ : b+h=f+d)
    (he : r^(a+h) + r^(b+g) = r^(e+d) + r^(f+c)) :
    b+c=d+a ∨ Shift a b c d e f g h := by
  have := pair_perm hr he
  unfold Shift
  omega

theorem plus_cross (hr : 1 < r) (hn : r ≠ 2) (hab : a ≤ b)
    (hcd : c ≤ d) (hef : e ≤ f) (hgh : g ≤ h)
    (he : (r^a+r^b)*(r^g+r^h) = (r^e+r^f)*(r^c+r^d)) :
    b+c=d+a ∨ Shift a b c d e f g h := by
  have h₀ : r^(a+g) + r^(a+h) + r^(b+g) + r^(b+h) =
      r^(e+c) + r^(e+d) + r^(f+c) + r^(f+d) := by
    simp only [pow_add]; linarith
  have h₁ := le_antisymm (plus_min hr hn hef hgh hab hcd h₀.symm)
    (plus_min hr hn hab hcd hef hgh h₀)
  rw [h₁] at h₀
  have h₂ : b+h=f+d := triple_max hr hn (b := a+h) (c := b+g) (e := e+d) (f := f+c)
    (by omega) (by omega) (by omega) (by omega) (by linarith)
  rw [h₂] at h₀
  exact last_pair hr h₁ h₂ (by linarith)

theorem minus_cross (hr : 1 < r) (hn : r ≠ 2) (hab : a < b) (hcd : c < d)
    (hef : e < f) (hgh : g < h)
    (he : (r^b-r^a)*(r^h-r^g) = (r^f-r^e)*(r^d-r^c)) :
    b+c=d+a ∨ Shift a b c d e f g h := by
  have h₀ : r^(a+g) + r^(b+h) + r^(f+c) + r^(e+d) =
      r^(e+c) + r^(f+d) + r^(b+g) + r^(a+h) := by
    simp only [pow_add]; linarith
  have h₁ := le_antisymm (minus_min hr hef hgh hab hcd h₀.symm)
    (minus_min hr hab hcd hef hgh h₀)
  rw [h₁] at h₀
  have h₃ : r^(b+h)+r^(f+c)+r^(e+d) = r^(f+d)+r^(b+g)+r^(a+h) := by linarith
  have ht := triple_match hr hn h₃
  have h₂ : b+h=f+d := by omega
  rw [h₂] at h₀
  exact last_pair hr h₁ h₂ (by linarith)

theorem mixed_cross (hr : 1 < r) (hn : r ≠ 2) (hab : a ≤ b) (hef : e ≤ f)
    (hac : a ≠ c) (hbc : b ≠ c)
    (he : (r^a+r^b-r^c)*r^h = (r^e+r^f-r^g)*r^d) :
    Shift a b c d e f g h := by
  have h₀ : r^(c+h) + r^(e+d) + r^(f+d) = r^(g+d) + r^(a+h) + r^(b+h) := by
    simp only [pow_add]; linarith
  have ht := triple_match hr hn h₀
  have h₁ : c+h=g+d := by omega
  rw [h₁] at h₀
  have h₂ := pair_unique hr (Nat.add_le_add_right hef d) (Nat.add_le_add_right hab h) (by linarith)
  unfold Shift
  omega

end Early.SumProduct
