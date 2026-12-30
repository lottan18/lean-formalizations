import LottTheorems.Simplex.GramShape
import LottTheorems.Simplex.Kitaoka

/-! Specializing the classical positive local-density product and the error term
with the precise determinant and minimum factors of Kitaoka's Theorems A–C. -/
namespace LottTheorems.Simplex
open Filter

/-- The analytic inequalities quoted in Lemma 5.1 imply its arithmetic input
for the original Gram matrix. The parameter D is the product of local densities
in Kitaoka's main term, with its uniform positive lower bound supplied by B. -/
theorem kitaokaLowerBound_of_density_and_error {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hk : 0 < k) (hd : 2*k+3 ≤ d) (hne : Nondegenerate Δ)
    (D : ℕ → ℝ) {arch c₀ E : ℝ} (harch : 0 < arch) (hc : 0 < c₀) (hE : 0 ≤ E)
    (hB : ∀ᶠ n : ℕ in atTop, c₀ ≤ D n)
    (hC : ∀ᶠ n : ℕ in atTop,
      let detFactor := (((n:ℝ) • (referenceGram Δ).map (Int.cast : ℤ → ℝ)).det)^(((d-(k+1):ℕ):ℝ)/2)
      |(gramRepresentationCount (anchoredRows Δ) n : ℝ) - arch*D n*detFactor| ≤
        E*(gramMinimum Δ n : ℝ)^(((k:ℝ)+1-(d:ℝ)/2)/2)*detFactor) : KitaokaLowerBound Δ := by
  let a := (((k*(d-(k+1)):ℕ):ℝ)/2)
  let e := (((k:ℝ)+1-(d:ℝ)/2)/2)
  let B := (((referenceGram Δ).map (Int.cast : ℤ → ℝ)).det)^(((d-(k+1):ℕ):ℝ)/2)
  let main := fun n : ℕ => arch*D n*(B*(n:ℝ)^a)
  have hpos : 0 < B := Real.rpow_pos_of_pos (referenceGram_posDef hne).det_pos _
  have he : e ≤ 0 := by
    have hm : 2*(k:ℝ)+3 ≤ (d:ℝ) := by exact_mod_cast hd
    dsimp [e]
    linarith
  apply kitaokaLowerBound_of_asymptotic Δ hd main (arch*c₀*B) (E*B) (by positivity)
  · filter_upwards [hB] with n hn
    change arch*c₀*B*(n:ℝ)^a ≤ arch*D n*(B*(n:ℝ)^a)
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn harch.le)
      (mul_nonneg hpos.le (Real.rpow_nonneg (Nat.cast_nonneg n) a))
    linarith only [hb]
  · filter_upwards [hC,eventually_ge_atTop 1] with n hn h₁
    dsimp only at hn
    rw [scaledGram_determinant_factor hne] at hn
    have hmin : (n:ℝ) ≤ (gramMinimum Δ n:ℝ) := by exact_mod_cast le_gramMinimum hk hne n
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hp := Real.rpow_le_rpow_of_nonpos hnpos hmin he
    change |(gramRepresentationCount (anchoredRows Δ) n:ℝ)-main n| ≤ E*B*(n:ℝ)^e*(n:ℝ)^a
    calc
      _ ≤ E*(gramMinimum Δ n:ℝ)^e*(B*(n:ℝ)^a) := hn
      _ ≤ E*(n:ℝ)^e*(B*(n:ℝ)^a) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hE)
        (mul_nonneg hpos.le (Real.rpow_nonneg (Nat.cast_nonneg n) a))
      _ = _ := by ring

end LottTheorems.Simplex
