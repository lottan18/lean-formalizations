import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Progressions.SelbergDensity

/-! Mellin parameters for the two copies of the Möbius sum.
The Fourier convention in mathlib has a factor of 2π in the phase. -/

open MeasureTheory Real
open scoped SchwartzMap FourierTransform
noncomputable section
namespace Progressions.Selberg

def freq (t : ℝ) : ℂ := 1 - 2 * (π : ℂ) * Complex.I * t
def z (R t : ℝ) : ℂ := freq t / (Real.log R : ℂ)

def Inversion (χ : ℝ → ℝ) (ψ : 𝓢(ℝ, ℂ)) : Prop :=
  ∀ {R : ℝ}, 1 < R → ∀ {d : ℕ}, 0 < d →
    (χ (Real.log d / Real.log R) : ℂ) = ∫ t : ℝ, ψ t * (d:ℂ)^(-z R t)

@[simp] theorem freq_re (t : ℝ) : (freq t).re = 1 := by simp [freq]

@[simp] theorem z_re (R t : ℝ) : (z R t).re = 1 / Real.log R := by
  rw [z,Complex.div_ofReal_re,freq_re]

theorem norm_shift_le {d : ℕ} {R : ℝ} (hd : 0 < d) (hR : 1 < R) (t : ℝ) :
    ‖(d:ℂ)^(-z R t)‖ ≤ 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hd,Complex.neg_re,z_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd)
    (neg_nonpos.mpr (one_div_pos.mpr (Real.log_pos hR)).le)

end Progressions.Selberg
