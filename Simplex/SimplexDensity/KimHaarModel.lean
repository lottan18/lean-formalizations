import SimplexDensity.KimFlagStatement
import Mathlib.MeasureTheory.Measure.Haar.Quotient
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Normalized fundamental-domain models for the flag mean

The normalization and transfer to the probability-frame interface are proved.
Existence of an arithmetic fundamental domain with finite volume and evaluation
of its flag integral remain explicit hypotheses, not asserted theorems.
-/

noncomputable section
open scoped BigOperators ENNReal Classical
open MeasureTheory Module SimplexDensity.LatticeGeometry

namespace SimplexDensity.LatticeCount

def normalizedDomainMeasure {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (D : Set X) : Measure X := (ν D)⁻¹ • ν.restrict D

theorem normalizedDomainMeasure_probability {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (D : Set X) (hzero : ν D ≠ 0) (hfinite : ν D ≠ ∞) :
    IsProbabilityMeasure (normalizedDomainMeasure ν D) := by
  constructor
  simp only [normalizedDomainMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hzero hfinite

theorem lintegral_normalizedDomainMeasure {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (D : Set X) (f : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂normalizedDomainMeasure ν D) = (ν D)⁻¹ * ∫⁻ x in D, f x ∂ν := by
  simp only [normalizedDomainMeasure, lintegral_smul_measure, smul_eq_mul]

/-- The unnormalized domain version of the exact mean. The domain volume is
included explicitly, so its conversion to probability measure is checked. -/
def KimFlagMeanOnDomain {X : Type*} [MeasurableSpace X] {n : ℕ}
    (ν : Measure X) (D : Set X) (frame : X → Ambient n ≃L[ℝ] Ambient n) : Prop :=
  ∀ k : ℕ, ∀ T : KimFlagType n k, ∀ H : Fin k → ℝ, (∀ i, 0 ≤ H i) →
    (∫⁻ x in D, transportedChainCount (frame x).toContinuousLinearMap T H ∂ν) =
      ν D * ENNReal.ofReal (kimFlagCoefficient T * ∏ i, H i ^ kimHeightExponent T i)

theorem kimFullFlagMean_normalizedDomain_iff {X : Type*} [MeasurableSpace X] {n : ℕ}
    (ν : Measure X) (D : Set X) (frame : X → Ambient n ≃L[ℝ] Ambient n)
    (hzero : ν D ≠ 0) (hfinite : ν D ≠ ∞) :
    KimFullFlagMean (normalizedDomainMeasure ν D) frame ↔ KimFlagMeanOnDomain ν D frame := by
  constructor
  · intro h k T H hH
    have hh := congrArg (fun z : ℝ≥0∞ => ν D * z) (h k T H hH)
    rw [lintegral_normalizedDomainMeasure, ← mul_assoc,
      ENNReal.mul_inv_cancel hzero hfinite, one_mul] at hh
    exact hh
  · intro h k T H hH
    rw [lintegral_normalizedDomainMeasure, h k T H hH, ← mul_assoc,
      ENNReal.inv_mul_cancel hzero hfinite, one_mul]

def fullMeanModelOfDomain {X : Type} [MeasurableSpace X] {n : ℕ}
    (ν : Measure X) (D : Set X) (frame : X → Ambient n ≃L[ℝ] Ambient n)
    (hdet : ∀ x, (frame x).toLinearMap.det = 1)
    (hmeas : Measurable (fun x => ‖(frame x).toContinuousLinearMap‖))
    (hzero : ν D ≠ 0) (hfinite : ν D ≠ ∞)
    (hmean : KimFlagMeanOnDomain ν D frame) : KimFullMeanModel n where
  Space := X
  measurableSpace := inferInstance
  measure := normalizedDomainMeasure ν D
  probability := normalizedDomainMeasure_probability ν D hzero hfinite
  frame := frame
  frame_det_one := hdet
  frame_norm_measurable := hmeas
  mean := (kimFullFlagMean_normalizedDomain_iff ν D frame hzero hfinite).mpr hmean

section Quotient

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] (ν : Measure X)

/-- The normalized probability measure downstairs, constructed without any
choice of a measurable representative for each orbit. -/
def normalizedDomainQuotient (D : Set X) : Measure (Quotient (MulAction.orbitRel G X)) :=
  (normalizedDomainMeasure ν D).map (Quotient.mk (MulAction.orbitRel G X))

theorem normalizedDomainQuotient_probability (D : Set X)
    (hzero : ν D ≠ 0) (hfinite : ν D ≠ ∞) :
    IsProbabilityMeasure (normalizedDomainQuotient (G := G) ν D) := by
  let : IsProbabilityMeasure (normalizedDomainMeasure ν D) :=
    normalizedDomainMeasure_probability ν D hzero hfinite
  exact Measure.isProbabilityMeasure_map measurable_quotient_mk''.aemeasurable

variable [Countable G] [MeasurableConstSMul G X] [SMulInvariantMeasure G X ν]

/-- Fundamental domains give the same normalized orbit measure. -/
theorem normalizedDomainQuotient_eq {D E : Set X}
    (hD : IsFundamentalDomain G D ν) (hE : IsFundamentalDomain G E ν) :
    normalizedDomainQuotient (G := G) ν D = normalizedDomainQuotient (G := G) ν E := by
  unfold normalizedDomainQuotient normalizedDomainMeasure
  rw [Measure.map_smul, Measure.map_smul, hD.measure_eq hE,
    IsFundamentalDomain.quotientMeasure_eq ν hD hE]

/-- Any invariant integrand has the same normalized average on every
fundamental domain, without introducing a quotient representative. -/
theorem lintegral_normalizedDomain_eq {D E : Set X}
    (hD : IsFundamentalDomain G D ν) (hE : IsFundamentalDomain G E ν)
    (f : X → ℝ≥0∞) (hf : ∀ g : G, ∀ x : X, f (g • x) = f x) :
    (∫⁻ x, f x ∂normalizedDomainMeasure ν D) =
      ∫⁻ x, f x ∂normalizedDomainMeasure ν E := by
  rw [lintegral_normalizedDomainMeasure, lintegral_normalizedDomainMeasure,
    hD.measure_eq hE, hD.setLIntegral_eq hE f hf]

theorem kimFlagMeanOnDomain_congr {n : ℕ} {D E : Set X}
    (hD : IsFundamentalDomain G D ν) (hE : IsFundamentalDomain G E ν)
    (frame : X → Ambient n ≃L[ℝ] Ambient n)
    (hinvariant : ∀ k, ∀ T : KimFlagType n k, ∀ H : Fin k → ℝ, ∀ g : G, ∀ x : X,
      transportedChainCount (frame (g • x)).toContinuousLinearMap T H =
        transportedChainCount (frame x).toContinuousLinearMap T H) :
    KimFlagMeanOnDomain ν D frame ↔ KimFlagMeanOnDomain ν E frame := by
  have hcount (k : ℕ) (T : KimFlagType n k) (H : Fin k → ℝ) :
      (∫⁻ x in D, transportedChainCount (frame x).toContinuousLinearMap T H ∂ν) =
        ∫⁻ x in E, transportedChainCount (frame x).toContinuousLinearMap T H ∂ν :=
    hD.setLIntegral_eq hE _ (hinvariant k T H)
  constructor
  · intro h k T H hH
    rw [←hcount k T H, ←hD.measure_eq hE]
    exact h k T H hH
  · intro h k T H hH
    rw [hcount k T H, hD.measure_eq hE]
    exact h k T H hH

omit [MeasurableConstSMul G X] in
/-- Positivity is a consequence of the fundamental-domain property and the
nonzero invariant measure; it need not be another arithmetic assumption. -/
theorem normalizedFundamentalDomain_probability {D : Set X} (hν : ν ≠ 0)
    (hD : IsFundamentalDomain G D ν) (hfinite : ν D ≠ ∞) :
    IsProbabilityMeasure (normalizedDomainMeasure ν D) :=
  normalizedDomainMeasure_probability ν D (hD.measure_ne_zero hν) hfinite

end Quotient

end SimplexDensity.LatticeCount
