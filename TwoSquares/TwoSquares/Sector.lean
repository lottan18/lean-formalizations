import TwoSquares.CRT
import TwoSquares.OddExact
import TwoSquares.DyadicExact

/-! # The global sector and nonnegativity of the main term -/
noncomputable section
namespace TwoSquares.Local

private theorem strict_mul_real {z w : ℂ} (hz : |z.im| < z.re) (hw : |w.im| < w.re)
    (h : z.im = 0) : |(z*w).im| < (z*w).re := by
  have hp : 0 < z.re := (abs_nonneg _).trans_lt hz
  rw [Complex.mul_re, Complex.mul_im, h, zero_mul, add_zero, zero_mul, sub_zero, abs_mul, abs_of_pos hp]
  exact mul_lt_mul_of_pos_left hw hp

theorem C_sector_with_odd (q : ℕ) (hq : 0 < q) (a : ℕ) (ha : q.Coprime a) :
    |(C q a).im| < (C q a).re ∧ (Odd q → (C q a).im = 0) := by
  induction q using Nat.recOnPosPrimePosCoprime generalizing a with
  | zero => omega
  | one => simp [C]
  | prime_pow p n hp hn =>
    have ha' : p.Coprime a :=
      Nat.Coprime.of_dvd_left (dvd_pow_self _ hn.ne') ha
    by_cases h : p = 2
    · subst p
      have hs := proposition_4_2 ha' n
      refine ⟨hs.2.trans_lt ((sub_lt_self _ (by positivity)).trans_eq hs.1.symm), ?_⟩
      intro ho
      have hev : 2 ∣ 2^n := dvd_pow_self _ hn.ne'
      exact False.elim ((Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hev)) ho)
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨hi, hr⟩ := proposition_4_1 h ha' n
      simpa [hi] using hr
  | coprime m n hm hn h ih jh =>
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    obtain ⟨u, hu, huc⟩ := exists_inverse h.symm
    obtain ⟨v, hv, hvc⟩ := exists_inverse h
    obtain ⟨h₁, h₂⟩ := Nat.coprime_mul_iff_left.mp ha
    obtain ⟨hs, hs'⟩ := ih (by omega) (a*u) (h₁.mul_right huc.symm)
    obtain ⟨ht, ht'⟩ := jh (by omega) (a*v) (h₂.mul_right hvc.symm)
    rw [C_crt h hu hv]
    constructor
    · by_cases ho : Odd m
      · exact strict_mul_real hs ht (hs' ho)
      · have hnodd : Odd n := by
          apply Nat.coprime_two_left.mp
          exact h.of_dvd_left (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho))
        rw [mul_comm]
        exact strict_mul_real ht hs (ht' hnodd)
    · intro ho
      obtain ⟨hmo, hno⟩ := Nat.odd_mul.mp ho
      simp [Complex.mul_im, hs' hmo, ht' hno]

/-- Section 4. For every reduced numerator, the complete sum has
strictly positive real part and lies strictly inside the sector ±π/4. -/
theorem C_sector {q a : ℕ} (hq : 0 < q) (ha : q.Coprime a) :
    |(C q a).im| < (C q a).re := by
  exact (C_sector_with_odd q hq a ha).1

theorem C_pos {q a : ℕ} (hq : 0 < q) (ha : q.Coprime a) : 0 < (C q a).re :=
  (abs_nonneg _).trans_lt (C_sector hq ha)

theorem main_nonneg {q a : ℕ} (hq : 0 < q) (ha : q.Coprime a)
    {I : ℂ} (hi : |I.im| ≤ I.re) : 0 ≤ (C q a * I).re := by
  rw [Complex.mul_re, sub_nonneg]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul (C_sector hq ha).le hi (abs_nonneg _) (C_pos hq ha).le

end TwoSquares.Local
