import LottTheorems.Simplex.KimCell
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Volume of the unipotent section

In column coordinates, U ↦ A U D⁻¹ has matrix (D⁻¹)ᵀ ⊗ A.
Consequently the inverse Jacobian is |det A|⁻ˢ |det D|ʳ.
This computes the full change of variables and in particular
the volume of the section used in the flag integral. -/

noncomputable section
open MeasureTheory Matrix
open scoped ENNReal Kronecker
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

def unitCell (r s : ℕ) : Set (Block r s) :=
  {U | ∀ i j, U i j ∈ Set.Ico (0:ℝ) 1}

theorem measurable_unitCell (r s : ℕ) : MeasurableSet (unitCell r s) := by
  rw [unitCell,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_Ico.preimage
    ((continuous_id (X:=Block r s)).matrix_elem i j).measurable

theorem volume_unitCell (r s : ℕ) : blockVolume r s (unitCell r s) = 1 := by
  have h : matrixCoords r s ⁻¹' unitCell r s =
      Set.univ.pi (fun _ : Fin s × Fin r => Set.Ico (0:ℝ) 1) := by
    ext v
    exact ⟨fun hv ij _ => hv ij.2 ij.1,fun hv i j => hv (j,i) (Set.mem_univ _)⟩
  rw [blockVolume,Measure.map_apply (matrixCoords r s).measurable (measurable_unitCell _ _),
    h,volume_pi_pi]
  simp [Real.volume_Ico]

theorem measurable_blockTransform (A : Block r r) (D : Block s s) :
    Measurable fun U : Block r s => A * U * D⁻¹ :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable

theorem blockTransform_coords (A : Block r r) (D : Block s s) :
    (fun U : Block r s => A * U * D⁻¹) ∘ matrixCoords r s =
      matrixCoords r s ∘ Matrix.toLin' ((D⁻¹)ᵀ ⊗ₖ A) := by
  funext v
  apply Matrix.vec_inj.mp
  change (A * matrixCoords r s v * D⁻¹).vec = Matrix.toLin' ((D⁻¹)ᵀ ⊗ₖ A) v
  rw [Matrix.toLin'_apply]
  have h := Matrix.kronecker_mulVec_vec A (matrixCoords r s v) (D⁻¹)ᵀ
  rw [Matrix.transpose_transpose] at h
  exact h.symm

theorem map_blockTransform {A : Block r r} {D : Block s s} (hA : A.det ≠ 0)
    (hD : D.det ≠ 0) :
    (blockVolume r s).map (fun U => A * U * D⁻¹) =
      ENNReal.ofReal (|A.det|⁻¹ ^ s * |D.det| ^ r) • blockVolume r s := by
  let M := (D⁻¹)ᵀ ⊗ₖ A
  have he : M.det = (D.det)⁻¹ ^ r * A.det ^ s := by
    unfold M; rw [Matrix.det_kronecker,Matrix.det_transpose,
      Matrix.det_nonsing_inv,Ring.inverse_eq_inv,Fintype.card_fin,Fintype.card_fin]
  have hn : M.det ≠ 0 := by
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hD)) (pow_ne_zero _ hA)
  have hd : |M.det⁻¹| = |A.det|⁻¹ ^ s * |D.det| ^ r := by
    rw [he,mul_inv,← inv_pow,← inv_pow,inv_inv,abs_mul,abs_pow,abs_pow,abs_inv,mul_comm]
  rw [blockVolume,Measure.map_map (measurable_blockTransform _ _) (matrixCoords r s).measurable,
    blockTransform_coords,← Measure.map_map (matrixCoords r s).measurable
      (Matrix.toLin' M).continuous_of_finiteDimensional.measurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hn,Measure.map_smul,hd]

theorem volume_unipotentCell {A : Block r r} {D : Block s s} (hA : A.det ≠ 0)
    (hD : D.det ≠ 0) :
    blockVolume r s (unipotentCell A D) = ENNReal.ofReal (|A.det|⁻¹ ^ s * |D.det| ^ r) := by
  have h := congrArg (fun μ : Measure (Block r s) => μ (unitCell r s)) (map_blockTransform hA hD)
  rw [Measure.map_apply (measurable_blockTransform _ _) (measurable_unitCell _ _),
    Measure.smul_apply,volume_unitCell,smul_eq_mul,mul_one] at h
  exact h

theorem lintegral_unipotentCell {A : Block r r} {D : Block s s} (hA : A.det ≠ 0)
    (hD : D.det ≠ 0) {f : Block r s → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ U in unipotentCell A D, f (A * U * D⁻¹) ∂blockVolume r s) =
      ENNReal.ofReal (|A.det|⁻¹ ^ s * |D.det| ^ r) *
        ∫⁻ V in unitCell r s, f V ∂blockVolume r s := by
  have h := setLIntegral_map (μ:=blockVolume r s) (measurable_unitCell _ _) hf
    (measurable_blockTransform A D)
  rw [map_blockTransform hA hD,setLIntegral_smul_measure,smul_eq_mul] at h
  exact h.symm

end LottTheorems.Simplex.Kim
