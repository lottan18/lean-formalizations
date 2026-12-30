import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Rational approximation and the choice of parameters

The Dirichlet approximation and the three balanced errors from the proof
of Theorem 1.1 of Fan–Lott–Magyar–Matolcsi–Ruzsa, arXiv:2611.05267v2.
-/

namespace LottTheorems.Cubes

/-- Section 5. The reduced rational `r` represents `a/q`; its denominator
determines the major/minor arc split at `Q`. The stronger `H+1` form of
Dirichlet's theorem gives the paper's bound on the error with constant one. -/
theorem exists_arc_approximation (θ : ℝ) {X Q : ℝ}
    (hQ : 1 ≤ Q) (hQX : Q ≤ X) :
    ∃ r : ℚ, 1 ≤ r.den ∧ (r.den : ℝ) ≤ X ^ 3 / Q ∧
      |θ - (r : ℝ)| ≤ 1 / (r.den : ℝ) ^ 2 ∧
      |θ - (r : ℝ)| ≤ Q / ((r.den : ℝ) * X ^ 3) := by
  have hX : 1 ≤ X := hQ.trans hQX
  have hQ₀ : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  let U := X ^ 3 / Q
  have hU : 1 ≤ U := by
    apply (le_div_iff₀ hQ₀).2
    have hf : 0 ≤ (X - 1) * (X + 1) * X := by positivity
    simpa using hQX.trans (by nlinarith : X ≤ X ^ 3)
  let H := ⌊U⌋₊
  have hH : 0 < H := Nat.floor_pos.mpr hU
  obtain ⟨r, herr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hH
  have hq : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hqH : (r.den : ℝ) ≤ H := by exact_mod_cast hden
  have hqU : (r.den : ℝ) ≤ U := hqH.trans (Nat.floor_le (by linarith : 0 ≤ U))
  have hUH : U < (H : ℝ) + 1 := Nat.lt_floor_add_one U
  have hweight : 1 / (((H : ℝ) + 1) * r.den) ≤ 1 / (U * r.den) :=
    one_div_le_one_div_of_le (mul_pos (by linarith) hq) (by gcongr)
  refine ⟨r, r.pos, hqU, ?_, ?_⟩
  · apply (herr.trans hweight).trans
    apply one_div_le_one_div_of_le (sq_pos_of_pos hq)
    rw [sq]
    gcongr
  · apply (herr.trans hweight).trans_eq
    dsimp [U]
    field_simp

/-- On a major arc (`q ≤ Q`), the rational approximation absorbs the
factor `1 + |β| X³` in the error of Lemma 4.2. -/
theorem major_arc_error_factor {q Q X β : ℝ} (hq : 0 < q) (hX : 0 < X)
    (hqQ : q ≤ Q) (hβ : |β| ≤ Q / (q * X ^ 3)) :
    q * (1 + |β| * X ^ 3) ≤ 2 * Q := by
  have h := (le_div_iff₀ (mul_pos hq (pow_pos hX 3))).mp hβ
  linarith only [h, hqQ]

/-- The three losses in Section 5 have the same order:
`R⁻¹`, `R³ Q/X`, and `R³ Q^(-1/4)` all equal `X^(-1/20)`. -/
theorem balanced_arc_errors {X : ℝ} (hX : 0 < X) :
    let R := X ^ (1 / 20 : ℝ)
    let Q := X ^ (4 / 5 : ℝ)
    R⁻¹ = X ^ (-1 / 20 : ℝ) ∧
      R ^ 3 * Q / X = X ^ (-1 / 20 : ℝ) ∧
      R ^ 3 * Q ^ (-1 / 4 : ℝ) = X ^ (-1 / 20 : ℝ) := by
  dsimp only
  rw [← Real.rpow_neg hX.le, ← Real.rpow_mul_natCast hX.le]
  constructor
  · congr 1
    norm_num
  constructor
  · rw [← Real.rpow_add hX, ← Real.rpow_sub_one' hX.le (by norm_num)]
    congr 1
    norm_num
  · rw [← Real.rpow_mul hX.le, ← Real.rpow_add hX]
    congr 1
    norm_num

end LottTheorems.Cubes
