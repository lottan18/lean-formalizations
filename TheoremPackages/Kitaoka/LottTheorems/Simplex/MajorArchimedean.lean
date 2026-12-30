import LottTheorems.Simplex.MinorEstimate
import LottTheorems.Simplex.AnalyticMajorBox
import LottTheorems.Simplex.ScaleCoverage

/-! The weighted archimedean moment with the actual ordered edges of the simplex. -/
namespace LottTheorems.Simplex
open MeasureTheory Finset UnitAddTorus
open scoped Classical ENNReal
noncomputable section
variable {K d P N : ℕ}

theorem card_ordered_edges (K : ℕ) : Fintype.card (SimplexEdge K) = K.choose 2 := by
  rw [← Fintype.card_congr (simplexEdgeEnumeration K),Fintype.card_fin]

def edgeTorus (θ : SimplexEdge K → ℝ) : UnitAddTorus (SimplexEdge K) := fun i => θ i

theorem continuous_edgeTorus : Continuous (edgeTorus (K := K)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)

theorem minorNorm_lift (P : ℕ) (C : BalancedCut K) (θ : SimplexEdge K → ℝ) :
    minorNorm P (edgeTorus θ) C = normalizedTorusCutNorm P
      (fun e => (minorRect C θ e : UnitAddCircle)) := by
  rw [minorNorm_real]
  apply congrArg (normalizedTorusCutNorm P)
  funext e
  have he (x : ℝ) : ((-2*x : ℝ) : UnitAddCircle) = (-2:ℤ) • (x : UnitAddCircle) := by
    simpa only [zsmul_eq_mul,Int.cast_neg,Int.cast_ofNat] using
      AddCircle.coe_zsmul (1:ℝ) (n := (-2:ℤ)) (x := x)
  simp only [minorRect,he,edgeRepresentative,AddCircle.coe_equivIco,edgeTorus]

theorem minorNorm_lift_edge (P : ℕ) [NeZero P] (θ : SimplexEdge K → ℝ)
    (e : SimplexEdge K) (C : BalancedCut K) (hc : orderedEdgeEquiv K e ∈ cutCoordinates C) :
    minorNorm P (edgeTorus θ) C ≤ cutOpNorm (oneEdgeKernel P (-2*θ e)) / P := by
  obtain ⟨⟨i,j⟩,hij⟩ := (cutRectIndices C).surjective ⟨orderedEdgeEquiv K e,hc⟩
  have edge {s t : ℕ} (z : Fin s × Fin t → ℝ) (i : Fin s) (j : Fin t) :
      normalizedTorusCutNorm P (fun e => (z e : UnitAddCircle)) ≤
        cutOpNorm (oneEdgeKernel P (z (i,j))) / P := by
    cases s with
    | zero => exact Fin.elim0 i
    | succ s =>
      cases t with
      | zero => exact Fin.elim0 j
      | succ t => exact normalizedTorusCutNorm_one_edge P z i j
  rw [minorNorm_lift]
  refine (edge (minorRect C θ) i j).trans_eq ?_
  simp only [minorRect,hij,Equiv.symm_apply_apply]

theorem continuous_lift_product (P : ℕ) (hK : 2 ≤ K) {b : ℝ} (hb : 0 ≤ b) :
    Continuous (fun θ : SimplexEdge K → ℝ => minorProduct P b (edgeTorus θ)) := by
  apply continuous_finsetProd
  intro C _
  apply Continuous.rpow_const _ (fun _ => Or.inr (mul_nonneg hb (balancedCutWeight_pos hK).le))
  simp_rw [minorNorm_lift]
  have h : Continuous (torusCutKernel P (s := K/2) (t := K-K/2)) :=
    continuous_matrix fun x y => (mFourier _).continuous
  apply Continuous.div_const
  apply (continuous_cutOpNorm.comp h).comp
  exact continuous_pi fun e => (AddCircle.continuous_mk' 1).comp
    (continuous_const.mul (continuous_apply _))

def archMass (K d N P : ℕ) (θ : SimplexEdge K → ℝ) : ℝ :=
  (1+(N:ℝ)^2*‖θ‖)^(minorGamma K d) * minorProduct P (2*balancedCutTau K d) (edgeTorus θ)

theorem archMass_nonneg (K d N P : ℕ) (θ : SimplexEdge K → ℝ) :
    0 ≤ archMass K d N P θ :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (minorProduct_nonneg _ _ _)

theorem continuous_archMass (N P : ℕ) (hK : 2 ≤ K) (hd : 4*K+4 ≤ d) :
    Continuous (archMass K d N P) := by
  have ht : 0 < balancedCutTau K d := by linarith [balancedCutTau_gt hK hd]
  exact ((continuous_const.add (continuous_const.mul continuous_norm)).rpow_const
    (fun _ => Or.inr (minor_cut_gamma_pos hK hd).1.le)).mul
      (continuous_lift_product _ hK (by positivity))

theorem angleBox_norm {E : Type*} [Fintype E] {r : ℝ} (hr : 0 ≤ r)
    {θ : E → ℝ} (hθ : θ ∈ angleBox r) : ‖θ‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).mpr fun i => (Real.norm_eq_abs _).trans_le (hθ i)

theorem compact_angleBox {E : Type*} [Fintype E] {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (angleBox (E := E) r) := by
  have heq : angleBox (E := E) r = Metric.closedBall 0 r := by
    ext θ
    simp [angleBox,Metric.mem_closedBall,pi_norm_le_iff_of_nonneg hr]
  rw [heq]
  exact isCompact_closedBall _ _

def archConstant (K d : ℕ) (A : ℝ) : ℝ :=
  (2:ℝ)^(minorGamma K d) * ∏ _C : BalancedCut K, A^(balancedCutWeight K)

theorem archConstant_nonneg (K d : ℕ) {A : ℝ} (hA : 0 ≤ A) : 0 ≤ archConstant K d A :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _) (prod_nonneg fun _ _ => Real.rpow_nonneg hA _)

set_option maxHeartbeats 650000 in
theorem major_arch_integral [NeZero P] (hK : 2 ≤ K) (hd : 4*K+4 ≤ d)
    {A : ℝ} (hA : 0 ≤ A) (hNP : N ≤ P)
    (hcount : ((orthogonalMatrixPairs (K/2) (K-K/2) (K+1) P).card : ℝ) ≤
      A*(P:ℝ)^((K+1)*K-2*(K/2)*(K-K/2)))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/(8*(P:ℝ))) :
    (∫ θ in angleBox r, archMass K d N P θ) ≤ archConstant K d A * ((P:ℝ)^(2*K.choose 2))⁻¹ := by
  have hpos := NeZero.pos P
  have hγ : 0 < minorGamma K d := (minor_cut_gamma_pos hK hd).1
  have : Nonempty (SimplexEdge K) := Fintype.card_pos_iff.mp (by
    rw [card_ordered_edges]; exact Nat.choose_pos hK)
  let cuts (e : SimplexEdge K) :=
    univ.filter (fun C : BalancedCut K => orderedEdgeEquiv K e ∈ cutCoordinates C)
  have h := weighted_displacement_integral_le_torus hpos cuts (fun _ => balancedCutWeight K)
    (minorNorm P) (minorGamma K d) (balancedCutTau K d) (2*(K:ℝ)+4)
    (fun _ => (balancedCutWeight_pos hK).le)
    (fun e => balancedCut_weight_sum_at_edge hK (orderedEdgeEquiv K e))
    (fun _ C => analyticCutNorm_nonneg P C _) (fun _ C => analyticCutNorm_le_one P C _)
    (fun θ e C hc => minorNorm_lift_edge P θ e C (mem_filter.mp hc).2)
    hγ.le (by positivity) (minor_cut_gamma_pos hK hd).2
  have hu := h.trans (mul_le_mul_right (minorProduct_full_moment hK hA hcount) _)
  have hsub : angleBox (E := SimplexEdge K) r ⊆ {θ | ‖θ‖ ≤ 1/(8*(P:ℝ))} :=
    fun _ hx => (angleBox_norm hr hx).trans hr'
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (archConstant_nonneg K d hA) (by positivity))).mp
  rw [ofReal_integral_eq_lintegral_ofReal
    ((continuous_archMass N P hK hd).continuousOn.integrableOn_compact (compact_angleBox hr))
    (Filter.Eventually.of_forall (archMass_nonneg _ _ _ _))]
  calc
    _ ≤ ∫⁻ θ in angleBox r, ENNReal.ofReal (archMass K d P P θ) := by
      refine lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) ?_ hγ.le) (minorProduct_nonneg _ _ _))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hNP) _) (norm_nonneg _))
    _ ≤ _ := (lintegral_mono_set hsub).trans (hu.trans_eq (by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),Real.rpow_neg (by positivity),
        show 2*(K.choose 2:ℝ) = ((2*K.choose 2:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast]
      simp only [archConstant,mul_assoc]))

end
end LottTheorems.Simplex
