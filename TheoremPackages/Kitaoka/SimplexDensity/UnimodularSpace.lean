import SimplexDensity.LatticeGeometry
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Countable.Basic

/-!
# Concrete unimodular frames and the integer subgroup

The real special linear group has its usual matrix topology and Borel sigma
algebra. It is locally compact and second countable. The integer special linear
group embeds as a countable, discrete, closed subgroup. Its real matrices act
on Euclidean space as determinant-one continuous linear equivalences.

The frame convention is the column action `x ↦ g x`; the represented lattice
is invariant under right integer multiplication. Inverse frames therefore
descend under left integer multiplication, matching left Haar fundamental
domains. This module constructs Haar measure but assumes no finite quotient
volume and no lattice mean-value formula.
-/

noncomputable section
open scoped MatrixGroups
open MeasureTheory Topology Matrix
open SimplexDensity.LatticeGeometry
namespace SimplexDensity.UnimodularSpace
set_option backward.isDefEq.respectTransparency false

abbrev RealSL (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) ℝ
abbrev IntegerSL (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) ℤ

instance realSL_measurableSpace (n : ℕ) : MeasurableSpace (RealSL n) := borel (RealSL n)
instance realSL_borelSpace (n : ℕ) : BorelSpace (RealSL n) := ⟨rfl⟩
instance realSL_secondCountable (n : ℕ) : SecondCountableTopology (RealSL n) :=
  inferInstanceAs (SecondCountableTopology {A : Fin n → Fin n → ℝ // Matrix.det A = 1})
instance realSL_locallyCompact (n : ℕ) : LocallyCompactSpace (RealSL n) := by
  letI : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

def integerCast (n : ℕ) : IntegerSL n →* RealSL n :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

theorem integerCast_injective (n : ℕ) : Function.Injective (integerCast n) :=
  Matrix.SpecialLinearGroup.map_intCast_injective

theorem integerCast_isClosedEmbedding (n : ℕ) : IsClosedEmbedding (integerCast n) :=
  Real.isClosedEmbedding_intCast.specialLinearGroup_map

def integerSubgroup (n : ℕ) : Subgroup (RealSL n) := (integerCast n).range

instance integerSL_countable (n : ℕ) : Countable (IntegerSL n) :=
  inferInstanceAs (Countable {A : Fin n → Fin n → ℤ // Matrix.det A = 1})

instance integerSubgroup_countable (n : ℕ) : Countable (integerSubgroup n) :=
  (Set.countable_range (integerCast n)).to_subtype

instance integerSubgroup_discrete (n : ℕ) : DiscreteTopology (integerSubgroup n) :=
  (integerCast_isClosedEmbedding n).isEmbedding.toHomeomorph.discreteTopology

theorem integerSubgroup_isClosed (n : ℕ) : IsClosed (integerSubgroup n : Set (RealSL n)) :=
  (integerCast_isClosedEmbedding n).isClosed_range

def frame {n : ℕ} (g : RealSL n) : Ambient n ≃L[ℝ] Ambient n :=
  (((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans (Matrix.SpecialLinearGroup.toLin' g)).trans
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).toContinuousLinearEquiv

theorem frame_toLinearMap {n : ℕ} (g : RealSL n) :
    (frame g).toLinearMap = Matrix.toEuclideanLin (g : Matrix (Fin n) (Fin n) ℝ) := rfl

theorem frame_det_one {n : ℕ} (g : RealSL n) : (frame g).toLinearMap.det = 1 := by
  rw [frame_toLinearMap, Matrix.toEuclideanLin_eq_toLin, LinearMap.det_toLin]
  exact g.property

def matrixOperator (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Ambient n →L[ℝ] Ambient n) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap

theorem frame_toContinuousLinearMap {n : ℕ} (g : RealSL n) :
    (frame g).toContinuousLinearMap = matrixOperator n (g : Matrix (Fin n) (Fin n) ℝ) := rfl

theorem frame_continuous {n : ℕ} :
    Continuous (fun g : RealSL n => (frame g).toContinuousLinearMap) := by
  simp only [frame_toContinuousLinearMap]
  exact (matrixOperator n).continuous_of_finiteDimensional.comp continuous_subtype_val

theorem frame_norm_continuous {n : ℕ} :
    Continuous (fun g : RealSL n => ‖(frame g).toContinuousLinearMap‖) :=
  frame_continuous.norm

theorem frame_norm_measurable {n : ℕ} :
    Measurable (fun g : RealSL n => ‖(frame g).toContinuousLinearMap‖) :=
  frame_norm_continuous.measurable

@[simp] theorem frame_apply {n : ℕ} (g : RealSL n) (x : Ambient n) (i : Fin n) :
    frame g x i = ∑ j, g i j * x j := rfl

theorem frame_mul {n : ℕ} (g h : RealSL n) :
    frame (g * h) = (frame h).trans (frame g) := by
  ext x i
  change (((g * h : RealSL n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ WithLp.ofLp x) i =
    ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ
      ((h : Matrix (Fin n) (Fin n) ℝ) *ᵥ WithLp.ofLp x)) i
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

@[simp] theorem frame_one (n : ℕ) : frame (1 : RealSL n) = ContinuousLinearEquiv.refl ℝ (Ambient n) := by
  ext x i
  change (((1 : RealSL n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ WithLp.ofLp x) i = x i
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

@[simp] theorem frame_inv {n : ℕ} (g : RealSL n) : frame g⁻¹ = (frame g).symm := by
  apply ContinuousLinearEquiv.ext
  funext x
  apply (frame g).injective
  have h := congrArg (fun e : Ambient n ≃L[ℝ] Ambient n => e x) (frame_mul g g⁻¹)
  simpa using h.symm

theorem frame_integerCast_apply {n : ℕ} (g : IntegerSL n) (x : Fin n → ℤ) :
    frame (integerCast n g) (integerEmbedding n x) =
      integerEmbedding n (Matrix.SpecialLinearGroup.toLin' g x) := by
  ext i
  simp only [frame_apply, integerEmbedding_apply]
  change (∑ j, (g i j : ℝ) * (x j : ℝ)) = ((∑ j, g i j * x j : ℤ) : ℝ)
  simp only [Int.cast_sum, Int.cast_mul]

/-- The lattice in Euclidean space represented by a special-linear frame. -/
def frameLattice {n : ℕ} (g : RealSL n) : Set (Ambient n) :=
  Set.range (fun x : Fin n → ℤ => frame g (integerEmbedding n x))

theorem frameLattice_right_integer {n : ℕ} (g : RealSL n) (h : IntegerSL n) :
    frameLattice (g * integerCast n h) = frameLattice g := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Matrix.SpecialLinearGroup.toLin' h x, ?_⟩
    rw [frame_mul]
    change _ = frame g (frame (integerCast n h) (integerEmbedding n x))
    rw [frame_integerCast_apply]
  · rintro ⟨x, rfl⟩
    refine ⟨(Matrix.SpecialLinearGroup.toLin' h).symm x, ?_⟩
    rw [frame_mul]
    change frame g (frame (integerCast n h) (integerEmbedding n _)) = _
    rw [frame_integerCast_apply, LinearEquiv.apply_symm_apply]

def inverseFrame {n : ℕ} (g : RealSL n) : Ambient n ≃L[ℝ] Ambient n := frame g⁻¹

theorem inverseFrame_det_one {n : ℕ} (g : RealSL n) :
    (inverseFrame g).toLinearMap.det = 1 := frame_det_one g⁻¹

theorem inverseFrame_norm_continuous {n : ℕ} :
    Continuous (fun g : RealSL n => ‖(inverseFrame g).toContinuousLinearMap‖) :=
  frame_norm_continuous.comp continuous_inv

theorem inverseFrame_norm_measurable {n : ℕ} :
    Measurable (fun g : RealSL n => ‖(inverseFrame g).toContinuousLinearMap‖) :=
  inverseFrame_norm_continuous.measurable

/-- Inverse frames descend under the left action of the integer subgroup. -/
theorem inverseFrameLattice_left_integer {n : ℕ} (h : IntegerSL n) (g : RealSL n) :
    frameLattice (integerCast n h * g)⁻¹ = frameLattice g⁻¹ := by
  rw [_root_.mul_inv_rev, ← map_inv]
  exact frameLattice_right_integer g⁻¹ h⁻¹

/-- A concrete left Haar measure on the real special linear group. -/
def haarMeasure (n : ℕ) : Measure (RealSL n) := Measure.haar

instance haarMeasure_isHaar (n : ℕ) : Measure.IsHaarMeasure (haarMeasure n) :=
  inferInstanceAs (Measure.IsHaarMeasure (Measure.haar : Measure (RealSL n)))

instance haarMeasure_sigmaFinite (n : ℕ) : SigmaFinite (haarMeasure n) :=
  inferInstanceAs (SigmaFinite (Measure.haar : Measure (RealSL n)))

end SimplexDensity.UnimodularSpace
