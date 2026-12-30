import LottTheorems.Simplex.NumeratorExponent
import LottTheorems.Simplex.UniformCutMoment
import LottTheorems.Simplex.NumeratorCRT
import LottTheorems.Simplex.AnalyticMomentScale

/-! # The modular numerator estimate, Lemma 8.5 -/

namespace LottTheorems.Simplex
noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
set_option maxHeartbeats 1250000

/-- Summing the fixed-edge estimates costs the number of edges. Removing the
counting-measure normalization cancels exactly the exponent L. -/
private theorem sum_unit_from_integrals {K : ℕ} {R : Type*} [Fintype R] [CommRing R]
    [MeasurableSpace R] [MeasurableSingletonClass R] [DecidablePred (IsUnit : R → Prop)] (τ δ : ℝ) (D : ℝ≥0∞)
    (hf : ∀ e : UnorderedSimplexEdge K,
      (∫⁻ a : UnorderedSimplexEdge K → R, if IsUnit (a e) then modularNumeratorWeight τ a else 0
        ∂Measure.pi (fun _ => (PMF.uniformOfFintype R).toMeasure)) ≤
      D * (Fintype.card R : ℝ≥0∞)^(-((K.choose 2 : ℝ)+δ))) :
    (∑ a : UnorderedSimplexEdge K → R, if ∃ e, IsUnit (a e) then modularNumeratorWeight τ a else 0) ≤
      ((K.choose 2 : ℝ≥0∞)*D) * (Fintype.card R : ℝ≥0∞)^(-δ) := by
  let Q : ℝ≥0∞ := Fintype.card R
  have hQ : Q ≠ 0 := by dsimp [Q]; exact_mod_cast (Fintype.card_ne_zero (α := R))
  have hQ' : Q ≠ ⊤ := ENNReal.natCast_ne_top _
  have hL : Fintype.card (UnorderedSimplexEdge K) = K.choose 2 := by
    simp [UnorderedSimplexEdge, simplexEdges]
  have he (e : UnorderedSimplexEdge K) :
      (∑ a : UnorderedSimplexEdge K → R, if IsUnit (a e) then modularNumeratorWeight τ a else 0) ≤
        D*Q^(-δ) := by
    have h := hf e
    rw [lintegral_uniform_coordinates, hL] at h
    change (∑ a : UnorderedSimplexEdge K → R, if IsUnit (a e) then modularNumeratorWeight τ a else 0)/Q^(K.choose 2) ≤ D*Q^(-((K.choose 2 : ℝ)+δ)) at h
    apply (ENNReal.div_le_iff (pow_ne_zero _ hQ) (ENNReal.pow_ne_top hQ')).mp at h
    calc
      _ ≤ _ := h
      _ = D*Q^(-δ) := by
        rw [mul_assoc, ← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ hQ hQ']
        congr 2
        ring
  calc
    _ ≤ ∑ a : UnorderedSimplexEdge K → R, ∑ e, if IsUnit (a e) then modularNumeratorWeight τ a else 0 :=
      Finset.sum_le_sum fun a _ => modularNumerator_some_unit_le_sum τ a
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _e : UnorderedSimplexEdge K, D*Q^(-δ) := Finset.sum_le_sum fun e _ => he e
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hL, nsmul_eq_mul, mul_assoc]

/-- For prime powers, Lemma 8.5 has the stronger decay Q^(-(1+2η)). -/
theorem modularNumerator_primePower_bound {K : ℕ} (hK : 2 ≤ K) (τ : ℝ) (hτ : (K : ℝ)+2 < τ) :
    let η := (τ-K)/2
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (m : ℕ),
      (∑ a : UnorderedSimplexEdge K → ZMod (p^m), if ∃ e, IsUnit (a e) then
        modularNumeratorWeight τ a else 0) ≤ ENNReal.ofReal C * ((p^m:ℕ):ℝ≥0∞)^(-(1+2*η)) := by
  let s := K/2-1
  let t := K-K/2-1
  have hs : s+1 = K/2 := by dsimp [s]; omega
  have ht : t+1 = K-K/2 := by dsimp [t]; omega
  have hst : (s+1)*(t+1) = K^2/4 := by rw [hs,ht,balanced_side_product]
  have hsum : (s:ℝ)+t+2 = K := by
    exact_mod_cast (by omega : s+t+2 = K)
  have hτ' : (s:ℝ)+t+1 < τ := by linarith
  obtain ⟨D,hD,hcut⟩ := pinnedCutFactor_primePower_bound s t τ hτ'
  let E := (ENNReal.ofReal D ^ balancedCutWeight K)^((balancedCuts K).card)
  let C : ℝ≥0∞ := (K.choose 2 : ℝ≥0∞)*E
  have hE : E ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_nonneg
    (balancedCutWeight_pos hK).le ENNReal.ofReal_ne_top)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hE
  refine ⟨max 1 C.toReal, le_max_left _ _, ?_⟩
  intro p hp m
  let R := ZMod (p^m)
  letI : MeasurableSpace R := ⊤
  letI : DiscreteMeasurableSpace R := ⟨fun _ => trivial⟩
  let δ := 1+2*((τ-(K:ℝ))/2)
  have hex : -(τ+(s:ℝ)*t) = -(((K^2/4 : ℕ):ℝ)+δ) := by
    rw [← hst]
    push_cast
    dsimp [δ]
    nlinarith only [hsum]
  have hQ : (((p^m : ℕ):ℝ≥0∞)) ≠ 0 := by
    exact_mod_cast pow_ne_zero m (Fact.out : Nat.Prime p).ne_zero
  have h := sum_unit_from_integrals (R := R) τ δ E (fun e => by
    rw [show Fintype.card R = p^m by exact ZMod.card _]
    apply (modularNumerator_unit_finner (R := R) hK τ e).trans
    refine le_trans (Finset.prod_le_prod' (fun C _ => ENNReal.rpow_le_rpow ?_
      (balancedCutWeight_pos hK).le)) (le_of_eq
        (pinned_exponent_product hK e (p^m : ℕ) (ENNReal.ofReal D) hQ (ENNReal.natCast_ne_top _) δ))
    let eS := Fintype.equivFinOfCardEq (show Fintype.card (cutSide C) = s+1 by
      rw [Fintype.card_coe, cutSide_card, hs])
    let eT := Fintype.equivFinOfCardEq (show Fintype.card ↥((cutSide C)ᶜ) = t+1 by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, cutSide_card, ht])
    simpa only [hex,hst] using hcut C eS eT e p m)
  rw [show Fintype.card R = p^m by exact ZMod.card _] at h
  apply h.trans
  apply mul_le_mul_left
  change C ≤ _
  conv_lhs => rw [← ENNReal.ofReal_toReal hC]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- Lemma 8.5, including the prescribed η and uniformity over all q ≥ 1. -/
theorem modularNumerator_decay {K d : ℕ} (hK : 2 ≤ K) (hd : 4*K+4 ≤ d) :
    let τ := balancedCutTau K d
    let η := (τ-K)/2
    1 < η ∧ ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q],
      (∑ a : UnorderedSimplexEdge K → ZMod q, if primitiveNumerator a then
        modularNumeratorWeight τ a else 0) ≤ ENNReal.ofReal D * (q:ℝ≥0∞)^(-(1+η)) := by
  let τ := balancedCutTau K d
  let η := (τ-(K:ℝ))/2
  have hτ := balancedCutTau_gt hK hd
  have hη : 1 < η := by dsimp [η,τ]; linarith
  obtain ⟨C,hC,hlocal⟩ := modularNumerator_primePower_bound hK τ hτ
  exact ⟨hη, modularNumerator_decay_of_primePower hK τ C η hC (by linarith)
    (fun p _ m _ => hlocal p m)⟩

end
end LottTheorems.Simplex
