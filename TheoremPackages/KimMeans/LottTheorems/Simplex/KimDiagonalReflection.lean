import LottTheorems.Simplex.KimDiagonal
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Reflections and the normalized frame variables

Conjugation by S is an involutive automorphism. By uniqueness it
multiplies left Haar measure by a nonnegative scalar, whose square
must be one. This argument works for any Haar normalization. -/

noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure SimplexDensity.UnimodularSpace
open scoped NNReal
namespace LottTheorems.Simplex.Kim

theorem involution_preserving {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (e : G ≃* G) (he : Continuous e)
    (hi : Function.Involutive e) : MeasurePreserving e μ μ := by
  have hs : Continuous e.symm := by
    have h : (e.symm : G → G) = e := by
      funext x
      exact e.injective ((e.apply_symm_apply x).trans (hi x).symm)
    rwa [h]
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ he hs
  let c := haarScalarFactor ν μ
  have hc : ν = c • μ := isMulLeftInvariant_eq_smul ν μ
  have ht : ν.map e = μ := by
    change (μ.map e).map e = μ
    rw [Measure.map_map he.measurable he.measurable,hi.comp_self,Measure.map_id]
  have hcc : (c*c) • μ = μ := by
    have h := congrArg (fun m : Measure G => m.map e) hc
    change ν.map e = (c • μ).map e at h
    rw [Measure.map_smul] at h
    rw [mul_smul,← hc]
    exact h.symm.trans ht
  have h1 : c*c = 1 := by
    have hs' (m : Measure G) [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant]
        (hm : m = μ) : haarScalarFactor m μ = 1 := by
      subst m
      exact haarScalarFactor_self μ
    have h := hs' _ hcc
    rwa [haarScalarFactor_smul,haarScalarFactor_self,smul_eq_mul,mul_one] at h
  have hreal : (c:ℝ) * c = 1 := by exact_mod_cast h1
  have h2 : c = 1 := NNReal.coe_injective (by
    rw [NNReal.coe_one]
    nlinarith [c.property])
  exact ⟨he.measurable,hc.trans (by rw [h2,one_smul])⟩

variable {r : ℕ}

def flipFrame (hr : 0 < r) (δ : Bool) (a : RealSL r) : RealSL r :=
  ⟨S r δ * a.val * S r δ,by
    rw [Matrix.det_mul,Matrix.det_mul,S_det hr,a.property,mul_one,determinantSign_mul_self]⟩

theorem flipFrame_twice (hr : 0 < r) (δ : Bool) :
    Function.Involutive (flipFrame hr δ) := by
  intro a
  apply Subtype.ext
  change S r δ * (S r δ * a.val * S r δ) * S r δ = a.val
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,S_mul_self,Matrix.one_mul,
    Matrix.mul_assoc,S_mul_self,Matrix.mul_one]

def flipEquiv (hr : 0 < r) (δ : Bool) : RealSL r ≃* RealSL r where
  toFun := flipFrame hr δ
  invFun := flipFrame hr δ
  left_inv := flipFrame_twice hr δ
  right_inv := flipFrame_twice hr δ
  map_mul' a b := by
    apply Subtype.ext
    change S r δ * (a.val*b.val) * S r δ =
      (S r δ * a.val * S r δ) * (S r δ * b.val * S r δ)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (S r δ) (S r δ),S_mul_self,Matrix.one_mul]

theorem flipFrame_continuous (hr : 0 < r) (δ : Bool) : Continuous (flipFrame hr δ) := by
  apply Continuous.subtype_mk
  exact (continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const

theorem flipFrame_preserving (hr : 0 < r) (δ : Bool) :
    MeasurePreserving (flipFrame hr δ) (haarMeasure r) (haarMeasure r) :=
  involution_preserving _ (flipEquiv hr δ) (flipFrame_continuous hr δ) (flipFrame_twice hr δ)

end LottTheorems.Simplex.Kim
