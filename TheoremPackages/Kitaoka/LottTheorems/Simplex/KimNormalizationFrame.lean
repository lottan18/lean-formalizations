import LottTheorems.Simplex.KimDiagonalSection

/-! # Normalization of the quotient frame

On the positive component of the section the lower diagonal block
is exp(t/s) d. Its inverse scales all vectors in the rank-k quotient
by exp(−t/s), hence their determinant by exp(−kt/s). -/

noncomputable section
open Matrix Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

theorem normalization_one (r s : ℕ) :
    tl (1 : P r s) = 1 ∧ br (1 : P r s) = 1 := by
  have h : upper (tl (1 : P r s)) (tr (1 : P r s)) (br (1 : P r s)) =
      upper (1 : Sq r ℝ) (0 : Rect r s ℝ) (1 : Sq s ℝ) := by
    exact (upper_recover (1 : P r s)).trans upper_one.symm
  exact ⟨(upper_injective h).1,(upper_injective h).2.2⟩

theorem abs_tl_inverse (p : P r s) : |(tl p⁻¹).det| = |(tl p).det|⁻¹ := by
  have h : (tl p⁻¹).det * (tl p).det = 1 := by
    rw [← Matrix.det_mul,← (blocks_mul p⁻¹ p).1,inv_mul_cancel,(normalization_one r s).1,
      Matrix.det_one]
  rw [eq_inv_of_mul_eq_one_left h,abs_inv]

theorem radial_positive (p : P r s) : 0 < |(tl p).det|⁻¹ :=
  inv_pos.mpr (abs_pos.mpr (tl_unit p).ne_zero)

theorem radial_log_det (hr : 0 < r) (hs : 0 < s) (p : P r s) :
    Real.log (|(tl p).det|⁻¹) = ((diagonalChart hr hs).symm (pairOf p)).2.1 := by
  rw [← radialFrames_first hr hs p]
  exact Real.log_exp _

theorem br_normalized (hr : 0 < r) (hs : 0 < s) (p : P r s)
    (hp : ((diagonalChart hr hs).symm (pairOf p)).1 = false) :
    br p = Real.exp (Real.log (|(tl p).det|⁻¹) / s) • (radialFrames hr hs p).2.2.val := by
  let y := (diagonalChart hr hs).symm (pairOf p)
  have h := congrArg (fun x : Diag r s => x.val.2)
    ((diagonalChart hr hs).apply_symm_apply (pairOf p))
  change signedFrame y.1 y.2.1 y.2.2.2 = br p at h
  rw [radial_log_det hr hs]
  change br p = Real.exp (y.2.1/s) • y.2.2.2.val
  rw [← h,signedFrame,signedPart,show y.1 = false from hp,S_false,Matrix.mul_one]

theorem br_inverse_normalized (hr : 0 < r) (hs : 0 < s) (p : P r s)
    (hp : ((diagonalChart hr hs).symm (pairOf p)).1 = false) :
    br p⁻¹ = Real.exp (-Real.log (|(tl p).det|⁻¹) / s) • ((radialFrames hr hs p).2.2⁻¹).val := by
  let d := (radialFrames hr hs p).2.2
  let t := Real.log (|(tl p).det|⁻¹)
  let M := Real.exp (-t / s) • (d⁻¹).val
  have h : br p * br p⁻¹ = 1 := by
    rw [← (blocks_mul p p⁻¹).2.2,mul_inv_cancel,(normalization_one r s).2]
  have hd : (d⁻¹).val * d.val = 1 := congrArg (fun x : RealSL s => x.val) (inv_mul_cancel d)
  have hM : M * br p = 1 := by
    rw [br_normalized hr hs p hp]
    change Real.exp (-t / s) • (d⁻¹).val * (Real.exp (t/s) • d.val) = _
    rw [Matrix.smul_mul,Matrix.mul_smul,hd,smul_smul,← Real.exp_add,neg_div,
      neg_add_cancel,Real.exp_zero,one_smul]
  change br p⁻¹ = M
  calc
    _ = (M * br p) * br p⁻¹ := by rw [hM,Matrix.one_mul]
    _ = M := by rw [Matrix.mul_assoc,h,Matrix.mul_one]

theorem transportedDet_scale (c : ℝ) (g : Ambient s →L[ℝ] Ambient s)
    (B : Submodule ℤ (Fin s → ℤ)) :
    transportedDet (c • g) B = |c| ^ finrank ℤ B * transportedDet g B := by
  change (c • (g.toLinearMap.domRestrict (realSpan B))).normDet * latticeDet B = _
  rw [LinearMap.normDet_smul,Real.norm_eq_abs,realSpan_rank_eq,mul_assoc,transportedDet]

theorem quotient_height_exp (hr : 0 < r) (hs : 0 < s) (p : P r s)
    (hp : ((diagonalChart hr hs).symm (pairOf p)).1 = false)
    (B : Submodule ℤ (Fin s → ℤ)) :
    transportedDet (matrixOperator s (br p⁻¹)) B =
      Real.exp (-Real.log (|(tl p).det|⁻¹) / s * (finrank ℤ B:ℝ)) *
        kimHeight B (radialFrames hr hs p).2.2 := by
  rw [br_inverse_normalized hr hs p hp,map_smul,transportedDet_scale,abs_of_pos (Real.exp_pos _),
    ← Real.exp_nat_mul,mul_comm (finrank ℤ B:ℝ),kimHeight,inverseFrame,frame_toContinuousLinearMap]

theorem quotient_height_rpow (hr : 0 < r) (hs : 0 < s) (p : P r s)
    (hp : ((diagonalChart hr hs).symm (pairOf p)).1 = false)
    (B : Submodule ℤ (Fin s → ℤ)) :
    transportedDet (matrixOperator s (br p⁻¹)) B =
      (|(tl p).det|⁻¹) ^ (-(finrank ℤ B:ℝ)/s) * kimHeight B (radialFrames hr hs p).2.2 := by
  rw [quotient_height_exp hr hs p hp B,Real.rpow_def_of_pos (radial_positive p)]
  congr 2
  ring

end LottTheorems.Simplex.Kim
