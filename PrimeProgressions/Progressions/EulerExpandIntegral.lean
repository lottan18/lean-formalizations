import Progressions.EulerExpandProduct
import Progressions.Frequency
import Mathlib.MeasureTheory.Integral.Pi

/-! Fourier inversion separately on the two divisor variables at each
site, with integrability on the full product of the frequency spaces. -/
open MeasureTheory
open scoped SchwartzMap
noncomputable section
namespace Progressions.Selberg
variable {α : Type} [Fintype α] {χ : ℝ → ℝ} {ψ : 𝓢(ℝ, ℂ)}
  {R : ℝ} {d : ℕ} {D : α → ℕ × ℕ}

def piece (ψ : 𝓢(ℝ, ℂ)) (R : ℝ) (d : ℕ) (t : ℝ) :=
  ψ t * dirichlet d (z R t)

def pairPiece (ψ : 𝓢(ℝ, ℂ)) (R : ℝ) (m : ℕ × ℕ) (t : ℝ × ℝ) :=
  piece ψ R m.1 t.1 * piece ψ R m.2 t.2

def kernel (ψ : 𝓢(ℝ, ℂ)) (t : α → ℝ × ℝ) := ∏ i, ψ (t i).1 * ψ (t i).2

def leftZ (R : ℝ) (t : α → ℝ × ℝ) (i : α) := z R (t i).1
def rightZ (R : ℝ) (t : α → ℝ × ℝ) (i : α) := z R (t i).2

theorem piece_eq (ψ : 𝓢(ℝ, ℂ)) (R : ℝ) (d : ℕ) :
    piece ψ R d = fun t =>
      (ArithmeticFunction.moebius d : ℂ) * (ψ t * (d:ℂ)^(-z R t)) := by
  funext t
  unfold piece dirichlet shiftPower
  ring

theorem piece_integrable (ψ : 𝓢(ℝ, ℂ)) (hr : 1 < R) (hd : 0 < d) :
    Integrable (piece ψ R d) := by
  rw [piece_eq]
  apply Integrable.const_mul
  apply ψ.integrable.mono
  · have hz : Continuous (fun t : ℝ => -z R t) := by unfold z freq; fun_prop
    exact (ψ.continuous.mul (hz.const_cpow (Or.inl (by exact_mod_cast hd.ne')))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_shift_le hd hr t)

theorem integral_piece (hi : Inversion χ ψ) (hr : 1 < R) (hd : 0 < d) :
    (∫ t, piece ψ R d t) = (coeff χ R d : ℂ) := by
  rw [piece_eq,integral_const_mul,coeff,Complex.ofReal_mul,Complex.ofReal_intCast,hi hr hd]

theorem integral_pairPiece (hi : Inversion χ ψ) (hr : 1 < R)
    {m : ℕ × ℕ} (hd : 0 < m.1 ∧ 0 < m.2) :
    (∫ t, pairPiece ψ R m t) = ((coeff χ R m.1 * coeff χ R m.2 : ℝ) : ℂ) := by
  unfold pairPiece
  rw [Complex.ofReal_mul,← integral_piece hi hr hd.1,← integral_piece hi hr hd.2]
  exact integral_prod_mul _ _

theorem kernel_mul_transform (ψ : 𝓢(ℝ, ℂ)) (R : ℝ) (D : α → ℕ × ℕ) (t : α → ℝ × ℝ) :
    kernel ψ t * transform D (leftZ R t) (rightZ R t) = ∏ i, pairPiece ψ R (D i) (t i) := by
  rw [kernel,transform,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold pairPiece piece leftZ rightZ
  ring

theorem transform_integrable (ψ : 𝓢(ℝ, ℂ)) (hr : 1 < R)
    (hd : ∀ i, 0 < (D i).1 ∧ 0 < (D i).2) :
    Integrable (fun t => kernel ψ t * transform D (leftZ R t) (rightZ R t)) := by
  simp_rw [kernel_mul_transform]
  exact Integrable.fintype_prod (μ:=fun _ => MeasureTheory.volume) (f:=fun i => pairPiece ψ R (D i))
    fun i => (piece_integrable ψ hr (hd i).1).mul_prod (piece_integrable ψ hr (hd i).2)

theorem integral_transform (hi : Inversion χ ψ) (hr : 1 < R)
    (hd : ∀ i, 0 < (D i).1 ∧ 0 < (D i).2) :
    (∫ t, kernel ψ t * transform D (leftZ R t) (rightZ R t)) = (multiplier χ R D : ℂ) := by
  simp_rw [kernel_mul_transform]
  rw [integral_fintype_prod_volume_eq_prod (fun i => pairPiece ψ R (D i)),
    multiplier,Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => integral_pairPiece hi hr (hd i)

end Progressions.Selberg
