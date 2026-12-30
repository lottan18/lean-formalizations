import TwoSquares.Shells

/-! Proposition 4.1. The value of σ is the quadratic character of −1
for odd s and one for even s. All powers with negative exponent are
written as quotients. -/
noncomputable section
namespace TwoSquares.Local
open Finset
variable {p : ℕ} [Fact p.Prime]

private theorem shell_formula {a s j : ℕ} (ho : p ≠ 2) (ha : p.Coprime a) (hj : 2*j < s) :
    ((p:ℂ)^(s-j) - p^(s-(j+1))) * ((p:ℂ)^(2*j) * G (p^(s-2*j)) a)^2 / ((p:ℂ)^s)^3 =
      (σ p s:ℂ) * (1-(p:ℂ)⁻¹) * ((p:ℂ)^j / p^s) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hσ : σ p (s-2*j) = σ p s := by
    unfold σ
    rw [show (s-2*j)%2 = s%2 by omega]
  rw [mul_pow _ (G _ _), G_odd_square ho ha, hσ,
    pow_sub₀ _ hp0 (show j ≤ s by omega), pow_sub₀ _ hp0 (show j+1 ≤ s by omega),
    pow_sub₀ _ hp0 hj.le, pow_succ, Nat.mul_comm 2 j, pow_mul]
  field_simp

/-- Equation (12), writing r as the natural number (s+1)/2. -/
theorem proposition_4_1_formula {a : ℕ} (ho : p ≠ 2) (ha : p.Coprime a) (s : ℕ) :
    C (p^s) a = ((p:ℂ)^((s+1)/2))⁻¹ + (σ p s:ℂ) * (1-(p:ℂ)⁻¹) *
      ∑ j ∈ range ((s+1)/2), (p:ℂ)^j / p^s := by
  have hp : p.Prime := Fact.out
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [C, T_shells hp ((s+1)/2) rfl, Nat.cast_pow, add_div, sum_div, mul_sum]
  congr 1
  · rw [pow_sub₀ _ hp0 (show (s+1)/2 ≤ s by omega)]
    field_simp
  · exact sum_congr rfl fun j hj => shell_formula ho ha (by have := mem_range.mp hj; omega)

/-- In the only case with a negative correction, (12) is exactly p^(-2r). -/
theorem C_odd_negative {a s : ℕ} (ho : p ≠ 2) (ha : p.Coprime a) (hs : σ p s = -1) :
    C (p^s) a = ((p:ℂ)^(s+1))⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : s%2 ≠ 0 := by
    intro h
    simp [σ, h] at hs
  let r := (s+1)/2
  have hsr : s+1 = r+r := by dsimp [r]; omega
  rw [proposition_4_1_formula ho ha, hs, ← sum_div]
  push_cast
  change ((p:ℂ)^r)⁻¹ + -1*(1-(p:ℂ)⁻¹)*((∑ j ∈ range r, (p:ℂ)^j) / p^s) = _
  have hgeom := mul_geom_sum (p:ℂ) r
  have hpow : (p:ℂ)^s * p = (p:ℂ)^r * p^r := by rw [← pow_succ, hsr, pow_add]
  rw [pow_succ]
  field_simp
  linear_combination hpow - (p:ℂ)^r * hgeom

theorem proposition_4_1 {a : ℕ} (ho : p ≠ 2) (ha : p.Coprime a) (s : ℕ) :
    (C (p^s) a).im = 0 ∧ 0 < (C (p^s) a).re := by
  have hp : p.Prime := Fact.out
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have hp' : (0:ℝ) < p := by linarith
  by_cases hs : σ p s = -1
  · rw [C_odd_negative ho ha hs, show ((p:ℂ)^(s+1))⁻¹ =
        ((((p:ℝ)^(s+1))⁻¹:ℝ):ℂ) by push_cast; rfl]
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    positivity
  have hs' : σ p s = 1 := by
    unfold σ at hs ⊢
    split
    · rfl
    · rename_i h
      rw [if_neg h] at hs
      exact of_not_not fun hn => hs ((quadraticChar_eq_neg_one_iff_not_one
        (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0))).mpr hn)
  let r := (s+1)/2
  have hC : C (p^s) a =
      ((((p:ℝ)^r)⁻¹ + (1-(p:ℝ)⁻¹) * ∑ j ∈ range r, (p:ℝ)^j / p^s : ℝ):ℂ) := by
    rw [proposition_4_1_formula ho ha, hs']
    simp [r]
  rw [hC, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)) (by positivity))⟩

end TwoSquares.Local
