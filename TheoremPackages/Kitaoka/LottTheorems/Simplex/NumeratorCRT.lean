import LottTheorems.Simplex.ArithmeticCRT
import LottTheorems.Simplex.PrimeFactorCost
import LottTheorems.Simplex.CutNumerator

/-! # The primitive numerator product in Lemma 8.5

Both the cut weight and the primitive sum over all edge coordinates
factor over the prime powers exactly dividing the modulus. -/

namespace LottTheorems.Simplex
noncomputable section
open scoped Classical ENNReal
set_option maxHeartbeats 1400000

private theorem component_eq_castHom {ι : Type*} {q : ℕ} (hq : q ≠ 0) (a : ι → ZMod q)
    (p : q.primeFactors) (i : ι) : numeratorCRT ι q hq a p i =
       ZMod.castHom (Nat.ordProj_dvd q (p:ℕ)) (primePowerComponent p) (a i) := by
  let f := (Pi.evalRingHom (fun j : q.primeFactors => primePowerComponent j) p).comp
    (ZMod.equivPi q hq).toRingHom
  have h : f = ZMod.castHom (Nat.ordProj_dvd q (p:ℕ)) (primePowerComponent p) :=
    Subsingleton.elim _ _
  exact congrArg (fun g : ZMod q →+* primePowerComponent p => g (a i)) h

theorem modularNumeratorWeight_primePower_product {K q : ℕ} [NeZero q] (hK : 2 ≤ K)
    (τ : ℝ) (a : UnorderedSimplexEdge K → ZMod q) :
    modularNumeratorWeight τ a = ∏ p : q.primeFactors,
      modularNumeratorWeight τ (numeratorCRT _ q (NeZero.ne q) a p) := by
  classical
  unfold modularNumeratorWeight
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro C _
  unfold arithmeticCutFactor
  rw [matrixImageCard_rpow_primePower_product (NeZero.ne q),
    ← ENNReal.prod_rpow_of_nonneg (balancedCutWeight_pos hK).le]
  apply Finset.prod_congr rfl
  intro p _
  have hM : (doubledCutMatrix C fun i => a i.val).map
      (ZMod.castHom (Nat.ordProj_dvd q (p:ℕ)) (primePowerComponent p)) =
      doubledCutMatrix C (fun i => numeratorCRT _ q (NeZero.ne q) a p i.val) := by
    ext i j
    simp only [Matrix.map_apply, doubledCutMatrix, component_eq_castHom, map_mul, map_ofNat]
  rw [hM]

/-- The exact primitive Chinese-remainder product before applying the local bounds. -/
theorem modularNumerator_primitive_sum_eq_product {K q : ℕ} [NeZero q] (hK : 2 ≤ K) (τ : ℝ) :
    (∑ a : UnorderedSimplexEdge K → ZMod q, if primitiveNumerator a then modularNumeratorWeight τ a else 0) =
      ∏ p : q.primeFactors, ∑ v : UnorderedSimplexEdge K → primePowerComponent p,
        if ∃ e, IsUnit (v e) then modularNumeratorWeight τ v else 0 := by
  classical
  calc
    _ = ∑ a : UnorderedSimplexEdge K → ZMod q, if primitiveNumerator a then
          ∏ p : q.primeFactors, modularNumeratorWeight τ (numeratorCRT _ q (NeZero.ne q) a p)
            else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          rw [modularNumeratorWeight_primePower_product hK τ a]
    _ = _ := sum_primitiveNumerator_crt (ι := UnorderedSimplexEdge K) (q := q) (B := ℝ≥0∞) (fun _ v => modularNumeratorWeight τ v)

/-- Passage from the prime-power estimate to (8.12) for every denominator. -/
theorem modularNumerator_decay_of_primePower {K : ℕ} (hK : 2 ≤ K) (τ C η : ℝ)
    (hC : 1 ≤ C) (hη : 0 < η)
    (hlocal : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), 0 < m →
      (∑ a : UnorderedSimplexEdge K → ZMod (p^m), if ∃ e, IsUnit (a e) then
        modularNumeratorWeight τ a else 0) ≤ ENNReal.ofReal C * ((p^m:ℕ):ℝ≥0∞)^(-(1+2*η))) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q],
      (∑ a : UnorderedSimplexEdge K → ZMod q, if primitiveNumerator a then
        modularNumeratorWeight τ a else 0) ≤ ENNReal.ofReal D * (q:ℝ≥0∞)^(-(1+η)) := by
  obtain ⟨D,hD,hbound⟩ := primePower_product_decay C η hC hη
  refine ⟨D,hD,?_⟩
  intro q hq
  rw [modularNumerator_primitive_sum_eq_product hK]
  apply hbound q (NeZero.ne q)
  intro p
  let hp := Nat.prime_of_mem_primeFactors p.property
  let : Fact p.val.Prime := ⟨hp⟩
  exact hlocal p.val (q.factorization p.val)
    (hp.factorization_pos_of_dvd (NeZero.ne q) (Nat.dvd_of_mem_primeFactors p.property))

end
end LottTheorems.Simplex
