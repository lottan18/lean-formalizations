import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# Fourier detection of finite systems of integer equations

The measure below is the product of the normalized Haar probability measures
on `ℝ / ℤ`.  The orthogonality formula is exact: its frequency vector is zero
if and only if every integer equation vanishes.
-/

open scoped BigOperators
open MeasureTheory

namespace SimplexDensity

noncomputable section

/-- Product probability Haar measure on the unit torus indexed by `E`. -/
def torusMeasure (E : Type*) [Fintype E] : Measure (UnitAddTorus E) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

instance torusMeasure_isProbability (E : Type*) [Fintype E] :
    IsProbabilityMeasure (torusMeasure E) := by
  unfold torusMeasure
  infer_instance

/-- Orthogonality detects simultaneous vanishing of finitely many integer equations. -/
theorem integral_monomial {E : Type*} [Fintype E] (n : E → ℤ) :
    (∫ β : UnitAddTorus E, UnitAddTorus.mFourier n β ∂torusMeasure E) =
      if n = 0 then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := E))) (0 : E → ℤ) n
  simpa only [torusMeasure, UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp,
    ← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add,
    neg_zero, add_zero, eq_comm, MeasureSpace.volume,
    instMeasureSpaceUnitAddCircle] using h

/-- Fourier monomials are integrable for normalized torus measure. -/
theorem integrable_monomial {E : Type*} [Fintype E] (n : E → ℤ) :
    Integrable (UnitAddTorus.mFourier n) (torusMeasure E) :=
  (UnitAddTorus.mFourier n).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The torus-valued phase associated with an integer coefficient vector. -/
def torusPhase {E : Type*} [Fintype E] (v : E → ℤ) (β : UnitAddTorus E) :
    UnitAddCircle := ∑ i : E, v i • β i

theorem fourier_sum {E : Type*} (s : Finset E) (n : ℤ) (β : E → UnitAddCircle) :
    fourier n (∑ i ∈ s, β i) = ∏ i ∈ s, fourier n (β i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi, fourier_apply,
      zsmul_add, AddCircle.toCircle_add, Circle.coe_mul] at ih ⊢
    rw [ih]

/-- The scale part of the vector Fourier phase is the one-dimensional Fourier
character evaluated at the template phase. -/
theorem monomial_smul {E : Type*} [Fintype E] (n : ℤ) (v : E → ℤ)
    (β : UnitAddTorus E) :
    UnitAddTorus.mFourier (n • v) β = fourier n (torusPhase v β) := by
  rw [torusPhase, fourier_sum]
  unfold UnitAddTorus.mFourier
  simp only [ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [fourier_apply, Pi.smul_apply, zsmul_eq_mul, mul_smul]
  norm_cast

/-- Exact orthogonality representation for a finite weighted count subject to
an arbitrary finite system of integer equations. -/
theorem finite_equation_count_integral {C E : Type*} [Fintype C] [Fintype E]
    (w : C → ℂ) (equation : C → E → ℤ) :
    (∑ c : C, if equation c = 0 then w c else 0) =
      ∫ β : UnitAddTorus E,
        ∑ c : C, w c * UnitAddTorus.mFourier (equation c) β ∂torusMeasure E := by
  classical
  rw [integral_finsetSum _ (fun c _ => (integrable_monomial (equation c)).const_mul (w c))]
  apply Finset.sum_congr rfl
  intro c hc
  rw [integral_const_mul, integral_monomial]
  by_cases h : equation c = 0 <;> simp [h]

/-- Factored orthogonality representation for equations `q c = scale a • v`.
The first factor depends only on the scale weight and the template; the
second is the configuration exponential sum. -/
theorem finite_scaled_equation_count_integral {C E I : Type*}
    [Fintype C] [Fintype E] [Fintype I]
    (w : I → ℂ) (scale : I → ℤ) (f : C → ℂ) (q : C → E → ℤ) (v : E → ℤ) :
    (∑ a : I, ∑ c : C, if q c - scale a • v = 0 then w a * f c else 0) =
      ∫ β : UnitAddTorus E,
        (∑ a : I, w a * UnitAddTorus.mFourier (-(scale a • v)) β) *
        (∑ c : C, f c * UnitAddTorus.mFourier (q c) β) ∂torusMeasure E := by
  classical
  have h := finite_equation_count_integral
    (fun p : I × C => w p.1 * f p.2)
    (fun p : I × C => q p.2 - scale p.1 • v)
  simp only [Fintype.sum_prod_type] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [] with β
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro c hc
  rw [sub_eq_add_neg, UnitAddTorus.mFourier_add]
  ring

/-- The finite Fourier transform of a nonnegative normalized scale weight. -/
def finiteScaleFourier {C : Type*} [Fintype C]
    (w : C → ℝ) (frequency : C → ℤ) (θ : UnitAddCircle) : ℂ :=
  ∑ c : C, (w c : ℂ) * fourier (-frequency c) θ

/-- A probability scale weight has Fourier transform bounded by one. -/
theorem norm_finiteScaleFourier_le_one {C : Type*} [Fintype C]
    (w : C → ℝ) (frequency : C → ℤ)
    (hw : ∀ c, 0 ≤ w c) (hsum : ∑ c : C, w c = 1) (θ : UnitAddCircle) :
    ‖finiteScaleFourier w frequency θ‖ ≤ 1 := by
  calc
    ‖finiteScaleFourier w frequency θ‖ ≤
        ∑ c : C, ‖(w c : ℂ) * fourier (-frequency c) θ‖ := norm_sum_le _ _
    _ = ∑ c : C, w c := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [norm_mul, show ‖fourier (-frequency c) θ‖ = 1 from Circle.norm_coe _,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw c)]
    _ = 1 := hsum

end

end SimplexDensity
