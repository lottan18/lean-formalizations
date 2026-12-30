import LottTheorems.Simplex.KimDiagonalIntegral
import LottTheorems.Simplex.KimCoordinates

/-! # The radial integral on the parabolic fundamental domain

The test function depends on the positive radius α = |det A|⁻¹
and the two normalized frames. The two determinant signs have
already been identified by the integer reflections. -/

noncomputable section
open MeasureTheory Matrix SimplexDensity.UnimodularSpace
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ} {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}

def radialFrames (hr : 0 < r) (hs : 0 < s) (p : P r s) : ℝ × RealSL r × RealSL s :=
  let y := (diagonalChart hr hs).symm (pairOf p)
  (Real.exp y.2.1,y.2.2)

theorem radialFrames_param (hr : 0 < r) (hs : 0 < s) (z : DiagCoords r s × Block r s) :
    radialFrames hr hs (param hr hs z) = (Real.exp z.1.2.1,z.1.2.2) := by
  obtain ⟨x,u⟩ := z
  have h : pairOf (param hr hs (x,u)) = diagonalChart hr hs x := pairOf_param _ _ _ _
  simp only [radialFrames,h,Homeomorph.symm_apply_apply]

theorem radialFrames_first (hr : 0 < r) (hs : 0 < s) (p : P r s) :
    (radialFrames hr hs p).1 = |(tl p).det|⁻¹ := by
  let e := diagonalChart hr hs
  have h := diagonal_abs_first hr hs (e.symm (pairOf p))
  change |(e (e.symm (pairOf p))).val.1.det| = _ at h
  rw [e.apply_symm_apply] at h
  change |(tl p).det| = (radialFrames hr hs p).1⁻¹ at h
  rw [h,inv_inv]

theorem measurable_radialFrames (hr : 0 < r) (hs : 0 < s) :
    Measurable (radialFrames hr hs) := by
  let : BorelSpace (P r s) := inferInstanceAs (BorelSpace (Subtype (· ∈ P r s)))
  have h : Continuous (pairOf (r:=r) (s:=s)) :=
    (continuous_tl.prodMk continuous_br).subtype_mk block_det
  have ht := (diagonalChart hr hs).symm.continuous.comp h
  exact (ht.snd.fst.rexp.prodMk ht.snd.snd).measurable

theorem lintegral_sectionOf_radial (hr : 0 < r) (hs : 0 < s)
    (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂)
    {f : ℝ × RealSL r × RealSL s → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in sectionOf hr hs (diagonalDomain D₁ D₂),
      f (radialFrames hr hs p) ∂parabolicMeasure hr hs) =
      ∫⁻ α in Set.Ioi (0:ℝ), ENNReal.ofReal (α^(r+s-1)) *
        (∫⁻ a in D₁, ∫⁻ d in D₂, f (α,a,d) ∂haarMeasure s ∂haarMeasure r) := by
  let : BorelSpace (P r s) := inferInstanceAs (BorelSpace (Subtype (· ∈ P r s)))
  have hE := measurable_sectionOf hr hs (measurable_diagonalDomain h₁ h₂)
  have hm : Measurable fun p => f (radialFrames hr hs p) :=
    hf.comp (measurable_radialFrames hr hs)
  rw [parabolicMeasure,setLIntegral_map hE hm (param hr hs).continuous.measurable,
    preimage_sectionOf]
  simp only [radialFrames_param]
  exact lintegral_diagonalDomain_with_cells hr hs h₁ h₂ hf

end LottTheorems.Simplex.Kim
