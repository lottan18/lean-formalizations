import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

/-! # Dirichlet approximation with an exact quadratic phase identity

The reduced rational approximation is represented by its nonnegative residue
modulo the denominator. The additive character absorbs this choice of residue.
-/

noncomputable section

namespace Squares.Dirichlet

/-- The canonical residue of a reduced rational numerator is coprime to its denominator. -/
lemma residue_coprime (r : ℚ) :
    ((r.num : ZMod r.den).val).Coprime r.den := by
  letI : NeZero r.den := ⟨r.den_nz⟩
  have hcop : IsCoprime r.num (r.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)
  have hunit : IsUnit (r.num : ZMod r.den) := by
    have := hcop.map (Int.castRingHom (ZMod r.den))
    exact isCoprime_zero_right.mp (by simpa using this)
  apply (ZMod.isUnit_iff_coprime _ _).mp
  simpa only [ZMod.natCast_zmod_val] using hunit

/-- Exact separation of a real quadratic phase into a rational character and error phase. -/
lemma rational_phase (θ : ℝ) (r : ℚ) (n : ℤ) :
    letI : NeZero r.den := ⟨r.den_nz⟩
    Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ)^2) =
      ZMod.stdAddChar (((r.num : ZMod r.den).val : ZMod r.den) * (n : ZMod r.den)^2) *
        Complex.exp (2 * Real.pi * Complex.I * (θ - r : ℝ) * (n : ℂ)^2) := by
  letI : NeZero r.den := ⟨r.den_nz⟩
  rw [ZMod.natCast_zmod_val]
  have he : (r.num : ZMod r.den) * (n : ZMod r.den)^2 =
      ((r.num*n^2 : ℤ) : ZMod r.den) := by simp
  rw [he, ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  push_cast
  rw [Rat.cast_def]
  ring

/-- Dirichlet approximation in the exact form needed for quadratic Gaussian sums. -/
theorem exists_quadratic_approximation (θ : ℝ) {H : ℝ} (hH : 2 ≤ H) :
    ∃ q a : ℕ, ∃ η : ℝ, ∃ hq : 0 < q,
      (q : ℝ) ≤ H ∧ a.Coprime q ∧ |η| ≤ 2 / ((q : ℝ)*H) ∧
      letI : NeZero q := ⟨hq.ne'⟩
      ∀ n : ℤ, Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ)^2) =
        ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)^2) *
          Complex.exp (2 * Real.pi * Complex.I * η * (n : ℂ)^2) := by
  have hHpos : 0 < H := by linarith
  have hfloor : 0 < ⌊H⌋₊ := Nat.floor_pos.mpr (by linarith)
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hfloor
  refine ⟨r.den, (r.num : ZMod r.den).val, θ-r, r.pos, ?_, residue_coprime r, ?_, ?_⟩
  · exact (Nat.cast_le.mpr hden).trans (Nat.floor_le hHpos.le)
  · have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    calc
      |θ - r| ≤ 1 / (((⌊H⌋₊ : ℝ) + 1) * r.den) := hr
      _ ≤ 1 / ((r.den : ℝ)*H) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos hd hHpos)
          (by nlinarith [Nat.lt_floor_add_one H])
      _ ≤ 2 / ((r.den : ℝ)*H) := by gcongr; norm_num
  · exact rational_phase θ r

end Squares.Dirichlet
