import LottTheorems.Simplex.KimDiagonalChart
import LottTheorems.Simplex.KimCellFubini
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The radial weight from the unipotent cell

For t = log α the cell has volume α^(r+s). The change from dt
to dα removes one power of α. We also give the formula restricted
by α ≤ H, which includes the case of an empty interval. -/

noncomputable section
open MeasureTheory Matrix SimplexDensity.UnimodularSpace
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {r s n : ℕ}

theorem diagonal_abs_first (hr : 0 < r) (hs : 0 < s) (y : DiagCoords r s) :
    |(diagonalChart hr hs y).val.1.det| = (Real.exp y.2.1)⁻¹ := by
  change |(signedFrame y.1 (-y.2.1) y.2.2.1).det| = _
  rw [signedFrame_det hr,abs_mul,abs_determinantSign,mul_one,abs_of_pos (Real.exp_pos _),
    Real.exp_neg]

theorem diagonal_abs_second (hr : 0 < r) (hs : 0 < s) (y : DiagCoords r s) :
    |(diagonalChart hr hs y).val.2.det| = Real.exp y.2.1 := by
  change |(signedFrame y.1 y.2.1 y.2.2.2).det| = _
  rw [signedFrame_det hs,abs_mul,abs_determinantSign,mul_one,abs_of_pos (Real.exp_pos _)]

theorem diagonal_weight (hr : 0 < r) (hs : 0 < s) (y : DiagCoords r s) :
    |(diagonalChart hr hs y).val.1.det|⁻¹ ^ s * |(diagonalChart hr hs y).val.2.det| ^ r =
      (Real.exp y.2.1)^(r+s) := by
  rw [diagonal_abs_first,diagonal_abs_second,inv_inv,mul_comm,← pow_add]

theorem diagonal_cell_volume (hr : 0 < r) (hs : 0 < s) (y : DiagCoords r s) :
    blockVolume r s (unipotentCell (diagonalChart hr hs y).val.1
      (diagonalChart hr hs y).val.2) = ENNReal.ofReal ((Real.exp y.2.1)^(r+s)) := by
  rw [volume_unipotentCell (diagonal_first_ne _) (diagonal_second_ne _),diagonal_weight]

def diagonalSection (hr : 0 < r) (hs : 0 < s) (E : Set (DiagCoords r s)) :=
  unipotentSection (fun y => (diagonalChart hr hs y).val.1)
    (fun y => (diagonalChart hr hs y).val.2) E

theorem measurable_diagonalSection (hr : 0 < r) (hs : 0 < s)
    {E : Set (DiagCoords r s)} (hE : MeasurableSet E) :
    MeasurableSet (diagonalSection hr hs E) := by
  have h := (diagonalChart hr hs).continuous.subtype_val
  exact measurable_unipotentSection h.fst.measurable h.snd.measurable hE

theorem lintegral_diagonalSection (hr : 0 < r) (hs : 0 < s)
    {E : Set (DiagCoords r s)} (hE : MeasurableSet E) {f : DiagCoords r s → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z in diagonalSection hr hs E, f z.1 ∂(diagonalMeasure r s).prod (blockVolume r s)) =
    ∫⁻ y in E, ENNReal.ofReal ((Real.exp y.2.1)^(r+s)) * f y ∂diagonalMeasure r s := by
  have h := (diagonalChart hr hs).continuous.subtype_val
  have h₁ (y : DiagCoords r s) (_ : y ∈ E) := diagonal_first_ne (diagonalChart hr hs y)
  have h₂ (y : DiagCoords r s) (_ : y ∈ E) := diagonal_second_ne (diagonalChart hr hs y)
  simpa only [diagonalSection,diagonal_weight] using lintegral_unipotentSection_base
    (diagonalMeasure r s) h.fst.measurable h.snd.measurable hE h₁ h₂ hf

theorem volume_diagonalSection (hr : 0 < r) (hs : 0 < s)
    {E : Set (DiagCoords r s)} (hE : MeasurableSet E) :
    (diagonalMeasure r s).prod (blockVolume r s) (diagonalSection hr hs E) =
    ∫⁻ y in E, ENNReal.ofReal ((Real.exp y.2.1)^(r+s)) ∂diagonalMeasure r s := by
  simpa only [setLIntegral_const,one_mul,mul_one] using
    lintegral_diagonalSection hr hs hE (f:=fun _ => 1) measurable_const

theorem diagonal_substitution_on (hn : 0 < n) {E : Set ℝ} (hE : MeasurableSet E)
    (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in E, ENNReal.ofReal ((Real.exp t)^n) * g (Real.exp t)) =
      ∫⁻ α in Real.exp '' E, ENNReal.ofReal (α^(n-1)) * g α := by
  have h : ∀ t ∈ E, HasDerivWithinAt Real.exp (Real.exp t) E t :=
    fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hE h Real.exp_injective.injOn]
  apply lintegral_congr
  intro t
  rw [abs_of_pos (Real.exp_pos _),← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← pow_succ',Nat.sub_add_cancel hn]

theorem diagonal_substitution (hn : 0 < n) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t : ℝ, ENNReal.ofReal ((Real.exp t)^n) * g (Real.exp t)) =
      ∫⁻ α in Set.Ioi (0:ℝ), ENNReal.ofReal (α^(n-1)) * g α := by
  simpa only [Set.image_univ,Real.range_exp,Measure.restrict_univ] using
    diagonal_substitution_on hn MeasurableSet.univ g

theorem diagonal_substitution_cutoff (hn : 0 < n) (H : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in {t : ℝ | Real.exp t ≤ H}, ENNReal.ofReal ((Real.exp t)^n) * g (Real.exp t)) =
      ∫⁻ α in Set.Ioc (0:ℝ) H, ENNReal.ofReal (α^(n-1)) * g α := by
  have him : Real.exp '' {t : ℝ | Real.exp t ≤ H} = Set.Ioc 0 H := by
    ext α
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨Real.exp_pos _,ht⟩
    · intro h
      exact ⟨Real.log α,(Real.exp_log h.1).le.trans h.2,Real.exp_log h.1⟩
  rw [← him]
  exact diagonal_substitution_on hn (measurableSet_le Real.continuous_exp.measurable
    measurable_const) g

end LottTheorems.Simplex.Kim
