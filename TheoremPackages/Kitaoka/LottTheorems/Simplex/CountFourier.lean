import LottTheorems.Simplex.ClosePhase
import LottTheorems.Simplex.MajorGlobal

/-! An L¹ estimate for the full box, on the whole torus and on the complement
of major arcs with fixed parameter. -/
namespace LottTheorems.Simplex
open Finset MeasureTheory UnitAddTorus
open scoped Classical ENNReal
noncomputable section
variable {K d N : ℕ}

def unitSum (K d N : ℕ) : UnitAddTorus (SimplexEdge K) → ℂ :=
  configurationFourierSum (d := d) N (fun _ _ => 1)

theorem unitSum_continuous (K d N : ℕ) : Continuous (unitSum K d N) :=
  continuous_configurationFourierSum _ _

theorem unitSum_integrable (K d N : ℕ) : Integrable (unitSum K d N) :=
  (unitSum_continuous _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem minorInputScale_unit (K d N : ℕ) (hn : 0 < N) :
    minorInputScale (K := K) (d := d) N (fun _ _ => 1) = (N:ℝ)^(K*d) := by
  have hN : 0 < (N:ℝ) := by positivity
  simp only [minorInputScale,one_pow,sum_const,card_box,nsmul_eq_mul,mul_one,prod_const,card_univ,
    Fintype.card_fin,Nat.cast_pow]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hN.le,← Real.rpow_mul_natCast hN.le,
    ← Real.rpow_add hN,← Real.rpow_natCast _ (K*d)]
  congr 1
  push_cast
  ring

theorem unitSum_integral_bound [NeZero N] (hK : 2 ≤ K) (hd : 4*K+4 ≤ d)
    {b A : ℝ} (hb' : b ≤ 2*balancedCutTau K d) (hA : 0 ≤ A)
    {s : Set (UnitAddTorus (SimplexEdge K))}
    (hint : (∫⁻ β in s, ENNReal.ofReal (minorProduct N b β)) ≤
      ENNReal.ofReal (A*(N:ℝ)^(-(2*(K.choose 2:ℝ))))) :
    (∫ β in s, ‖unitSum K d N β‖) ≤ A*(N:ℝ)^(countExponent K d) := by
  have hn := NeZero.pos N
  have hN : 0 < (N:ℝ) := by positivity
  have hτ : 0 < balancedCutTau K d := by linarith [balancedCutTau_gt hK hd]
  have hpt (β : UnitAddTorus (SimplexEdge K)) :
      ‖unitSum K d N β‖ ≤ (N:ℝ)^(K*d)*minorProduct N b β := by
    rw [← minorInputScale_unit K d N hn]
    apply (minor_configuration_product (d := d) (N := N) hK (fun _ _ => 1) β).trans
    apply mul_le_mul_of_nonneg_left _ (minorInputScale_nonneg _ _)
    apply prod_le_prod (fun C _ => Real.rpow_nonneg (analyticCutNorm_nonneg _ C _) _)
    intro C _
    have hw := balancedCutWeight_pos hK
    refine Real.rpow_le_rpow_of_exponent_ge_of_imp
      (show 0 ≤ minorNorm N β C from analyticCutNorm_nonneg _ C _)
      (analyticCutNorm_le_one _ C _) (mul_le_mul_of_nonneg_right hb' hw.le) ?_
    intro _ h
    exact False.elim ((by positivity : 0 < 2*balancedCutTau K d*balancedCutWeight K).ne' h)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (unitSum_integrable K d N).norm.integrableOn
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
  calc
    _ ≤ ∫⁻ β in s, ENNReal.ofReal ((N:ℝ)^(K*d)) * ENNReal.ofReal (minorProduct N b β) := by
      apply lintegral_mono
      intro β
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpt β)
    _ = ENNReal.ofReal ((N:ℝ)^(K*d)) * ∫⁻ β in s, ENNReal.ofReal (minorProduct N b β) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
      apply (mul_le_mul_right hint _).trans_eq
      rw [← ENNReal.ofReal_mul (by positivity),Real.rpow_neg hN.le,
        show 2*(K.choose 2:ℝ) = ((2*K.choose 2:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast,
        countExponent,pow_sub₀ _ hN.ne' (twice_edges_le hK hd)]
      congr 1
      ring

/-- The major-arc cutoff needed to make the L¹ tail small is independent of
the target and N. The full L¹ bound is also uniform. -/
theorem uniform_unitSum_bounds (hK : 2 ≤ K) (hd : 4*K+4 ≤ d) (hmat : BalancedMatrixBound K) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ N : ℕ, Q ≤ N →
    (∫ β, ‖unitSum K d N β‖) ≤ C*(N:ℝ)^(countExponent K d) ∧
    (∫ β in (torusMajorArcs Q N)ᶜ, ‖unitSum K d N β‖) ≤ ε*(N:ℝ)^(countExponent K d) := by
  obtain ⟨A,hA,hm⟩ := hmat
  let C := ∏ _C : BalancedCut K, A^(balancedCutWeight K)
  let G := minorGamma K d/(K.choose 2:ℝ)
  have hG : 0 < G := div_pos (minor_cut_gamma_pos hK hd).1 (Nat.cast_pos.mpr (Nat.choose_pos hK))
  refine ⟨C,prod_pos (fun _ _ => Real.rpow_pos_of_pos hA _),fun ε hε => ?_⟩
  have ht := (tendsto_rpow_neg_atTop hG).const_mul (minorConstant K d A)
  rw [mul_zero] at ht
  obtain ⟨Q,hQ,hq⟩ := ((Filter.eventually_ge_atTop (2:ℝ)).and
    (ht.eventually (gt_mem_nhds hε))).exists
  have hq' : minorConstant K d A * Q^(-G) < ε := hq
  refine ⟨Q,hQ,fun N hn => ?_⟩
  have hN : 0 < N := Nat.cast_pos.mp (by linarith : (0:ℝ)<N)
  have : NeZero N := ⟨hN.ne'⟩
  constructor
  · rw [← MeasureTheory.setIntegral_univ]
    apply unitSum_integral_bound hK hd (b := 2*(K:ℝ)+4)
      (by linarith [balancedCutTau_gt hK hd]) (prod_nonneg fun _ _ => Real.rpow_nonneg hA.le _)
    rw [Measure.restrict_univ]
    exact minorProduct_full_moment hK hA.le (hm N hN)
  · have ha : 0 ≤ minorConstant K d A * Q^(-G) :=
      mul_nonneg (minorConstant_nonneg _ _ hA.le) (Real.rpow_nonneg (by linarith) _)
    exact (unitSum_integral_bound hK hd le_rfl ha
      (minorProduct_integral hK hd hA.le (hm N hN) hQ hn le_rfl)).trans
        (mul_le_mul_of_nonneg_right hq'.le (by positivity))

end
end LottTheorems.Simplex
