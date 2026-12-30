import LottTheorems.Simplex.KimNormalizationFrame
import LottTheorems.Simplex.KimInsideHeight

/-! The radial scaling on the inner member is opposite to the
scaling on a sublattice of the quotient. -/
open Matrix Module SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
open SimplexDensity.LatticeCount
noncomputable section
namespace LottTheorems.Simplex.Kim.Inside
variable {r s : ℕ}

theorem tl_normalized (hr : 0 < r) (hs : 0 < s) (p : P r s)
    (hp : ((diagonalChart hr hs).symm (pairOf p)).1 = false) :
    tl p = Real.exp (-Real.log (|(tl p).det|⁻¹) / r) • (radialFrames hr hs p).2.1.val := by
  let y := (diagonalChart hr hs).symm (pairOf p)
  have h := congrArg (fun x : Diag r s => x.val.1)
    ((diagonalChart hr hs).apply_symm_apply (pairOf p))
  change signedFrame y.1 (-y.2.1) y.2.2.1 = tl p at h
  rw [radial_log_det hr hs]
  change tl p = Real.exp (-y.2.1/r) • y.2.2.1.val
  rw [← h,signedFrame,signedPart,show y.1 = false from hp,S_false,Matrix.mul_one]

theorem tl_inverse_normalized (hr : 0 < r) (hs : 0 < s) (p : P r s)
    (hp : ((diagonalChart hr hs).symm (pairOf p)).1 = false) :
    tl p⁻¹ = Real.exp (Real.log (|(tl p).det|⁻¹) / r) • ((radialFrames hr hs p).2.1⁻¹).val := by
  let d := (radialFrames hr hs p).2.1
  let t := Real.log (|(tl p).det|⁻¹)
  let M := Real.exp (t / r) • (d⁻¹).val
  have h : tl p * tl p⁻¹ = 1 := by
    rw [← (blocks_mul p p⁻¹).1,mul_inv_cancel,(normalization_one r s).1]
  have hd : (d⁻¹).val * d.val = 1 := congrArg (fun x : RealSL r => x.val) (inv_mul_cancel d)
  have hM : M * tl p = 1 := by
    rw [tl_normalized hr hs p hp]
    change Real.exp (t / r) • (d⁻¹).val * (Real.exp (-t/r) • d.val) = _
    rw [Matrix.smul_mul,Matrix.mul_smul,hd,smul_smul,← Real.exp_add,neg_div,
      add_neg_cancel,Real.exp_zero,one_smul]
  change tl p⁻¹ = M
  calc
    _ = (M * tl p) * tl p⁻¹ := by rw [hM,Matrix.one_mul]
    _ = M := by rw [Matrix.mul_assoc,h,Matrix.mul_one]

theorem inside_height_exp (hr : 0 < r) (hs : 0 < s) (p : P r s)
    (hp : ((diagonalChart hr hs).symm (pairOf p)).1 = false)
    (B : Submodule ℤ (Fin r → ℤ)) :
    transportedDet (matrixOperator r (tl p⁻¹)) B =
      Real.exp (Real.log (|(tl p).det|⁻¹) / r * (finrank ℤ B:ℝ)) *
        kimHeight B (radialFrames hr hs p).2.1 := by
  rw [tl_inverse_normalized hr hs p hp,map_smul,transportedDet_scale,abs_of_pos (Real.exp_pos _),
    ← Real.exp_nat_mul,mul_comm (finrank ℤ B:ℝ),kimHeight,inverseFrame,frame_toContinuousLinearMap]

end LottTheorems.Simplex.Kim.Inside
end
