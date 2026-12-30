import LottTheorems.Simplex.ScaleArcs

/-! # Removing the bounded dyadic weight before (9.6) -/

namespace LottTheorems.Simplex
open Finset MeasureTheory UnitAddTorus
noncomputable section

/-- The multilinear sum Sβ from Section 5, with all inputs supported in the ambient box. -/
def configurationFourierSum {K d : ℕ} (N : ℕ) (F : Fin K → Point d → ℝ)
    (β : UnitAddTorus (SimplexEdge K)) : ℂ :=
  ∑ z ∈ Fintype.piFinset (fun _ : Fin K ↦ box d N),
    mFourier (edgeDistance z) β * ∏ i, (F i (z i):ℂ)

/-- Reindex the ambient product of finite boxes by one box-valued input at each vertex. -/
theorem configurationFourierSum_eq_sum_box {K d : ℕ} (N : ℕ) (F : Fin K → Point d → ℝ)
    (β : UnitAddTorus (SimplexEdge K)) :
    configurationFourierSum N F β = ∑ z : Fin K → ↥(box d N),
      mFourier (edgeDistance (fun i ↦ (z i).val)) β * ∏ i, (F i (z i).val:ℂ) := by
  classical
  let T := Fintype.piFinset (fun _ : Fin K ↦ box d N)
  let e : ↥T ≃ (Fin K → ↥(box d N)) :=
    { toFun := fun z i ↦ ⟨z.val i,Fintype.mem_piFinset.mp z.property i⟩
      invFun := fun z ↦ ⟨fun i ↦ (z i).val,Fintype.mem_piFinset.mpr fun i ↦ (z i).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  unfold configurationFourierSum
  rw [← Finset.sum_coe_sort]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

theorem continuous_configurationFourierSum {K d : ℕ} (N : ℕ) (F : Fin K → Point d → ℝ) :
    Continuous (configurationFourierSum N F) := by
  classical
  exact continuous_finsetSum _ (fun z _ ↦ (mFourier _).continuous.mul continuous_const)

/-- The dyadic average contains R² summands of absolute value one. Consequently
it may be dropped from any restricted contribution when bounding the absolute value. -/
theorem arcContribution_norm_le {K d : ℕ} (Δ : Fin K → Point d) (N R : ℕ)
    (F : Fin K → Point d → ℝ) (s : Set (UnitAddTorus (SimplexEdge K))) :
    ‖arcContribution Δ N R F s‖ ≤ ∫ β in s, ‖configurationFourierSum N F β‖ := by
  classical
  let W (β : UnitAddTorus (SimplexEdge K)) :=
    ∑ n ∈ Ico (R^2) (2*R^2), mFourier (-(fun e ↦ (n:ℤ)*edgeDistance Δ e)) β
  have hW (β) : ‖W β‖ ≤ (R:ℝ)^2 := calc
    _ ≤ ∑ n ∈ Ico (R^2) (2*R^2), ‖mFourier (-(fun e ↦ (n:ℤ)*edgeDistance Δ e)) β‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ico (R^2) (2*R^2), (1:ℝ) := sum_le_sum fun n _ ↦
      ((mFourier _).norm_coe_le_norm β).trans_eq mFourier_norm
    _ = _ := by simp [show 2*R^2-R^2 = R^2 by omega]
  have hS := continuous_configurationFourierSum N F
  have hI : IntegrableOn (fun β ↦ ‖configurationFourierSum N F β‖) s :=
    (integrableOn_univ.mp (hS.norm.continuousOn.integrableOn_compact isCompact_univ)).integrableOn
  have hWc : Continuous W := continuous_finsetSum _ fun n _ ↦ (mFourier _).continuous
  have hWS : Integrable (fun β => ‖W β * configurationFourierSum N F β‖) volume := integrableOn_univ.mp ((hWc.mul hS).norm.continuousOn.integrableOn_compact isCompact_univ)
  rw [arcContribution, norm_div, norm_pow, Complex.norm_natCast]
  apply div_le_of_le_mul₀ (sq_nonneg _) (integral_nonneg (fun _ ↦ norm_nonneg _))
  rw [mul_comm _ ((R:ℝ)^2), ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono hWS.integrableOn (hI.const_mul _)
  intro β
  change ‖W β * configurationFourierSum N F β‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hW β) (norm_nonneg _)

end
end LottTheorems.Simplex
