import LottTheorems.Simplex.KimMinkowski
import LottTheorems.Simplex.KimNormalizationFrameGrid
import LottTheorems.Simplex.KimNormalizationFramePower

/-! Finite covolume by induction. The rank-one unfolding is available
before normalizing Haar measure. A fixed ball contains a nonzero lattice
vector by Minkowski, hence at least one primitive line. -/
noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {n : ℕ}

structure Domain (n : ℕ) where
  set : Set (RealSL n)
  measurable : MeasurableSet set
  fundamental : KimDomain set
  positive : 0 < haarMeasure n set
  finite : haarMeasure n set ≠ ∞

theorem finite_one (D : Set (RealSL 1)) : haarMeasure 1 D ≠ ∞ := by
  have h : D ⊆ {(1 : RealSL 1)} := by
    intro x _
    apply mem_singleton_iff.mpr
    apply Subtype.ext
    ext i j
    have h := x.property
    rw [Matrix.det_fin_one] at h
    fin_cases i
    fin_cases j
    simpa using h
  exact ne_of_lt ((measure_mono h).trans_lt measure_singleton_lt_top)

theorem finite_step (hs : 0 < n) (V : Domain n)
    {D : Set (RealSL (1+n))} (hd : MeasurableSet D) (td : KimDomain D)
    {H : ℝ} (hH : 0 ≤ H) (hline : ∀ x : RealSL (1+n), 1 ≤ quotientCount 1 H x) :
    haarMeasure (1+n) D ≠ ∞ := by
  obtain ⟨D₁,h₁,t₁,_⟩ := exists_kimDomain 1
  obtain ⟨c,_,hc,h,_⟩ := both_orders one_pos hs
  have hq := h.single hd td h₁ t₁ V.measurable V.fundamental hH
  have hf : quotientIntegral D 1 H ≠ ∞ := by
    rw [hq]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc.ne (finite_one D₁)) V.finite)
      ENNReal.ofReal_ne_top
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hf)
  simpa only [setLIntegral_one,quotientIntegral] using
    (lintegral_mono (μ := (haarMeasure (1+n)).restrict D)
      (f := fun _ => (1:ℝ≥0∞)) (g := quotientCount 1 H) hline)

end LottTheorems.Simplex.Kim
end
