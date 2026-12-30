import LottTheorems.Simplex.CountFourier
import LottTheorems.Simplex.NearData

/-! Congruent neighboring edge targets have close representation numbers.
This lets a lower bound for an open neighborhood give a pointwise count. -/
namespace LottTheorems.Simplex
open Finset Filter MeasureTheory UnitAddTorus Topology
open scoped Classical
noncomputable section
variable {K d N m : ℕ}

def targetCount (d N : ℕ) (v : EdgeTarget K) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin K => box d N)).filter (fun z => edgeDistance z = v)).card

theorem targetCount_scaled (Δ : Fin K → Point d) (N n : ℕ) :
    targetCount d N (scaledTarget Δ n) = (configurationTuples Δ N n).card := by
  unfold targetCount scaledTarget configurationTuples
  simp only [edgeDistance_scale_iff]

def targetKernel (d N : ℕ) (v : EdgeTarget K) (β : UnitAddTorus (SimplexEdge K)) : ℂ :=
  mFourier (-v) β * unitSum K d N β

theorem targetKernel_integrable (d N : ℕ) (v : EdgeTarget K) : Integrable (targetKernel d N v) :=
  ((mFourier (-v)).continuous.mul (unitSum_continuous K d N)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_targetKernel (d N : ℕ) (v : EdgeTarget K) :
    (∫ β, targetKernel d N v β) = (targetCount d N v : ℂ) := by
  have he (β : UnitAddTorus (SimplexEdge K)) : targetKernel d N v β =
      ∑ z ∈ Fintype.piFinset (fun _ : Fin K => box d N), mFourier (edgeDistance z - v) β := by
    simp only [targetKernel,unitSum,configurationFourierSum,Complex.ofReal_one,prod_const_one,
      mul_one,mul_sum,sub_eq_add_neg,mFourier_add]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (mFourier _).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp_rw [integral_edgePhase]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

theorem targetKernel_norm_sub (d N : ℕ) (v w : EdgeTarget K)
    (β : UnitAddTorus (SimplexEdge K)) :
    ‖targetKernel d N w β - targetKernel d N v β‖ =
      ‖mFourier (v-w) β - 1‖ * ‖unitSum K d N β‖ := by
  have he : (mFourier (v-w) β - 1) * targetKernel d N v β =
      targetKernel d N w β - targetKernel d N v β := by
    rw [sub_mul,one_mul]
    unfold targetKernel
    rw [← mul_assoc,← mFourier_add,show v-w + -v = -w by abel]
  rw [← he,norm_mul]
  unfold targetKernel
  rw [norm_mul,targetPhase_norm,one_mul]

theorem targetKernel_diff_bound {s : Set (UnitAddTorus (SimplexEdge K))}
    (d N : ℕ) (v w : EdgeTarget K) (b : ℝ) (hb : ∀ β ∈ s, ‖mFourier (v-w) β - 1‖ ≤ b)
    (hs : MeasurableSet s) :
    ‖∫ β in s, targetKernel d N w β - targetKernel d N v β‖ ≤
      b * ∫ β in s, ‖unitSum K d N β‖ := by
  rw [← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((targetKernel_integrable d N w).sub
      (targetKernel_integrable d N v)).norm.integrableOn
    ((unitSum_integrable K d N).norm.const_mul b).integrableOn
  filter_upwards [ae_restrict_mem hs] with β hβ
  rw [Pi.sub_apply,targetKernel_norm_sub]
  exact mul_le_mul_of_nonneg_right (hb β hβ) (norm_nonneg _)

theorem targetCount_diff {Q δ : ℝ} (hQ : 0 ≤ Q) (hδ : 0 ≤ δ) (hN : 0 < N)
    {v w : EdgeTarget K} (h : CloseTargets N (Nat.factorial ⌊Q⌋₊) δ v w) (d : ℕ) :
    (targetCount d N v : ℝ) - targetCount d N w ≤
      2*Real.pi*(Fintype.card (SimplexEdge K))*(Q*δ) * (∫ β, ‖unitSum K d N β‖) +
      2*(∫ β in (torusMajorArcs Q N)ᶜ, ‖unitSum K d N β‖) := by
  let S := torusMajorArcs (K := K) Q N
  have hs : MeasurableSet S := measurableSet_torusMajorArcs _ _
  let f := fun β => targetKernel d N w β - targetKernel d N v β
  have hi : Integrable f := (targetKernel_integrable d N w).sub (targetKernel_integrable d N v)
  have hm := targetKernel_diff_bound d N v w _ (fun _ hβ => phase_small_on_major hQ hδ hN h hβ) hs
  have hm' := hm.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (unitSum_integrable K d N).norm
      (Eventually.of_forall fun _ => norm_nonneg _)) (by positivity))
  have hm'' := targetKernel_diff_bound d N v w 2 (fun β _ => by
    simpa [targetPhase_norm,one_add_one_eq_two] using (norm_sub_le (mFourier (v-w) β) (1:ℂ))) hs.compl
  apply le_trans _ (add_le_add hm' hm'')
  apply le_trans _ (norm_add_le (∫ β in S, f β) (∫ β in Sᶜ, f β))
  rw [integral_add_compl hs hi]
  unfold f
  rw [integral_sub (targetKernel_integrable _ _ _) (targetKernel_integrable _ _ _),
      integral_targetKernel, integral_targetKernel, norm_sub_rev]
  exact (le_abs_self ((targetCount d N v:ℝ) - targetCount d N w) |>.trans_eq
    (by rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
      Complex.ofReal_natCast,Complex.ofReal_natCast]))

theorem targetCount_transfer (hK : 2 ≤ K) (hd : 4*K+4 ≤ d) (hmat : BalancedMatrixBound K)
    {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    ∃ m : ℕ, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ ∀ᶠ N : ℕ in atTop,
    ∀ v w : EdgeTarget K, CloseTargets N m δ v w →
      (targetCount d N v : ℝ) ≤ targetCount d N w + ε*(N:ℝ)^(countExponent K d) := by
  obtain ⟨C,hC,h⟩ := uniform_unitSum_bounds hK hd hmat
  obtain ⟨Q,hQ,hb⟩ := h (ε/4) (by positivity)
  let D := 2*Real.pi*(Fintype.card (SimplexEdge K))*Q*C
  have hQ' : 0 < Q := by linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let δ := min a ((ε/2)/(D+1))
  have hδ : 0 < δ := lt_min ha (by positivity)
  have hδ' : D*δ ≤ ε/2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < D+1)).mp (show δ ≤ ε/2/(D+1) from min_le_right _ _)
    linarith
  refine ⟨_,Nat.factorial_pos ⌊Q⌋₊,δ,hδ,min_le_left _ _,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop Q)]
    with N hN
  have hn : 0 < N := Nat.cast_pos.mp (hQ'.trans_le hN)
  intro v w hw
  obtain ⟨hf,hm⟩ := hb N hN
  apply sub_le_iff_le_add'.mp
  apply (targetCount_diff hQ'.le hδ.le hn hw d).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hf (by positivity))
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))).trans
  have hh := mul_le_mul_of_nonneg_right hδ' (by positivity : 0 ≤ (N:ℝ)^(countExponent K d))
  dsimp only [D] at hh
  linarith

end
end LottTheorems.Simplex
