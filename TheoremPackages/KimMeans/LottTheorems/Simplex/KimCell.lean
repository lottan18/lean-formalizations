import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix

/-! # Unipotent coordinates in Kim's flag integral

Write the upper right block of the unipotent matrix as U.
Conjugation by the diagonal blocks changes this coordinate to
A U D⁻¹. In the latter coordinate the integer action is just
translation. We use half-open intervals to obtain a unique
representative even on the boundary. -/

noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
namespace LottTheorems.Simplex.Kim

abbrev Block (r s : ℕ) := Matrix (Fin r) (Fin s) ℝ
abbrev IntBlock (r s : ℕ) := Matrix (Fin r) (Fin s) ℤ

scoped instance blockMeasurable (r s : ℕ) : MeasurableSpace (Block r s) := borel _
scoped instance blockBorel (r s : ℕ) : BorelSpace (Block r s) := ⟨rfl⟩
scoped instance blockSecond (r s : ℕ) : SecondCountableTopology (Block r s) :=
  inferInstanceAs (SecondCountableTopology (Fin r → Fin s → ℝ))

variable {r s : ℕ}

def matrixCoords (r s : ℕ) : (Fin s × Fin r → ℝ) ≃ᵐ Block r s where
  toFun v := Matrix.of fun i j => v (j,i)
  invFun U := U.vec
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (continuous_matrix fun i j => continuous_apply (j,i)).measurable
  measurable_invFun := (continuous_pi fun ji : Fin s × Fin r =>
    (continuous_id (X:=Block r s)).matrix_elem ji.2 ji.1).measurable

/-- Lebesgue measure on the entries, with one unit of measure per unit cube. -/
def blockVolume (r s : ℕ) : Measure (Block r s) :=
  Measure.map (matrixCoords r s) volume

instance blockSigmaFinite (r s : ℕ) : SigmaFinite (blockVolume r s) :=
  (matrixCoords r s).sigmaFinite_map

def castBlock (Z : IntBlock r s) : Block r s := Z.map fun z => (z:ℝ)

@[simp] theorem castBlock_apply (Z : IntBlock r s) (i : Fin r) (j : Fin s) :
    castBlock Z i j = (Z i j:ℝ) := rfl

/-- The half-open parallelepiped in the unipotent coordinate. -/
def unipotentCell (A : Block r r) (D : Block s s) : Set (Block r s) :=
  {U | ∀ i j, (A * U * D⁻¹) i j ∈ Set.Ico (0:ℝ) 1}

theorem measurable_unipotentCell (A : Block r r) (D : Block s s) :
    MeasurableSet (unipotentCell A D) := by
  have h : Continuous fun U : Block r s => A * U * D⁻¹ :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  rw [unipotentCell,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_Ico.preimage (h.matrix_elem i j).measurable

theorem unipotent_translate {A : Block r r} {D : Block s s} (hA : A.det ≠ 0)
    (hD : D.det ≠ 0) (U : Block r s) (Z : IntBlock r s) :
    A * (U + A⁻¹ * castBlock Z * D) * D⁻¹ = A * U * D⁻¹ + castBlock Z := by
  rw [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mul,
    Matrix.mul_assoc (castBlock Z) D D⁻¹,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD),Matrix.mul_one]

theorem unipotentCell_iff {A : Block r r} {D : Block s s} (hA : A.det ≠ 0)
    (hD : D.det ≠ 0) (U : Block r s) (Z : IntBlock r s) :
    U + A⁻¹ * castBlock Z * D ∈ unipotentCell A D ↔
      Z = Matrix.of (fun i j => -⌊(A * U * D⁻¹) i j⌋) := by
  have h (x : ℝ) (z : ℤ) : x + z ∈ Set.Ico (0:ℝ) 1 ↔ z = -⌊x⌋ := by
    have ht : x + z ∈ Set.Ico (0:ℝ) 1 ↔ ⌊x+(z:ℝ)⌋ = 0 := by
      rw [Int.floor_eq_iff,Set.mem_Ico,Int.cast_zero,zero_add]
    rw [ht,Int.floor_add_intCast]
    omega
  rw [unipotentCell,Set.mem_ofPred_eq,unipotent_translate hA hD,← Matrix.ext_iff]
  simp only [Matrix.add_apply,castBlock_apply,Matrix.of_apply,h]

theorem unipotentCell_transversal {A : Block r r} {D : Block s s} (hA : A.det ≠ 0)
    (hD : D.det ≠ 0) (U : Block r s) :
    ∃! Z : IntBlock r s, U + A⁻¹ * castBlock Z * D ∈ unipotentCell A D := by
  simp only [unipotentCell_iff hA hD]
  exact existsUnique_eq

end LottTheorems.Simplex.Kim
