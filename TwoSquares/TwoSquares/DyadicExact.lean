import TwoSquares.Shells

/-! Proposition 4.2. The nonzero imaginary shells have s−2j ≥ 2. -/
noncomputable section
namespace TwoSquares.Local
open Finset

def binaryShell (a s j : ℕ) : ℂ :=
  ((2:ℂ)^(s-j) - 2^(s-(j+1))) * ((2:ℂ)^(2*j) * G (2^(s-2*j)) a)^2 / ((2:ℂ)^s)^3

theorem binaryShell_eval {a s j : ℕ} (ha : Nat.Coprime 2 a) (hj : j < s/2) :
    binaryShell a s j = ψ 4 a * ((2:ℂ)^j / 2^s) := by
  let n := s-2*j-2
  have h : s-2*j = n+2 := by dsimp [n]; omega
  have hg := G_dyadic ha n
  rw [show (8:ℂ)*2^n = 2 * 2^(n+2) by ring, ← h] at hg
  have h0 : (2:ℂ) ≠ 0 := by norm_num
  rw [binaryShell, mul_pow _ (G _ _), hg, pow_sub₀ _ h0 (show j ≤ s by omega),
    pow_sub₀ _ h0 (show j+1 ≤ s by omega), pow_sub₀ _ h0 (show 2*j ≤ s by omega),
    pow_succ, Nat.mul_comm 2 j, pow_mul]
  field_simp
  ring

theorem C_binary_formula {a : ℕ} (ha : Nat.Coprime 2 a) (s : ℕ) :
    C (2^s) a = ((2:ℂ)^((s+1)/2))⁻¹ + ψ 4 a * (((2:ℂ)^(s/2)-1) / 2^s) := by
  have h0 : (2:ℂ) ≠ 0 := by norm_num
  have he : ∑ j ∈ range (s/2), (2:ℂ)^j = 2^(s/2)-1 := by
    simpa [show (2:ℂ)-1=1 by norm_num] using mul_geom_sum (2:ℂ) (s/2)
  rw [C, T_shells Nat.prime_two ((s+1)/2) rfl, Nat.cast_pow, Nat.cast_ofNat, add_div, sum_div]
  congr 1
  · rw [pow_sub₀ _ h0 (show (s+1)/2 ≤ s by omega)]
    field_simp
  · change (∑ j ∈ range ((s+1)/2), binaryShell a s j) = _
    rw [← sum_subset (s₁:=range (s/2)) (range_mono (by omega)) (f:=binaryShell a s) ?_,
      ← he, sum_div, mul_sum]
    · exact sum_congr rfl fun j hj => binaryShell_eval ha (mem_range.mp hj)
    · intro j hj hk
      simp only [mem_range] at hj hk
      rw [binaryShell, show s-2*j = 1 by omega, pow_one, G_two ha]
      simp

theorem proposition_4_2 {a : ℕ} (ha : Nat.Coprime 2 a) (s : ℕ) :
    (C (2^s) a).re = ((2:ℝ)^((s+1)/2))⁻¹ ∧
    |(C (2^s) a).im| ≤ ((2:ℝ)^((s+1)/2))⁻¹ - ((2:ℝ)^s)⁻¹ := by
  let r := (s+1)/2
  have he : ((2:ℂ)^(s/2)-1) / 2^s = ((2:ℂ)^r)⁻¹ - ((2:ℂ)^s)⁻¹ := by
    have hp : (2:ℂ)^(s/2) * 2^r = 2^s := by rw [← pow_add, show s/2+r=s by dsimp [r]; omega]
    field_simp
    linear_combination hp
  let t : ℝ := ((2:ℝ)^r)⁻¹ - ((2:ℝ)^s)⁻¹
  have ht : 0 ≤ t := sub_nonneg.mpr (inv_anti₀ (by positivity : (0:ℝ) < 2^r)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show r ≤ s by dsimp [r]; omega)))
  have hc : C (2^s) a = (((2:ℝ)^r)⁻¹:ℝ) + ψ 4 a * (t:ℂ) := by
    rw [C_binary_formula ha, he]
    dsimp [t,r]
    push_cast
    rfl
  change _ = ((2:ℝ)^r)⁻¹ ∧ _ ≤ t
  rw [hc, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im]
  rcases ψ_four_pm ha with h|h <;> simp [h, abs_of_nonneg ht]

end TwoSquares.Local
