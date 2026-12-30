import GroupIntersective.RiceFactor

/-! # Uniformity in the auxiliary polynomial

Use the small-prime split of `two_pow_omega` with a constant
depending on k in place of 2. Apply (7.1) before paying q^ε.
-/
noncomputable section
open Polynomial Finset Real Filter
open scoped Classical
namespace GroupIntersective.Rice

theorem coeff_pow_omega (M : ℝ) (hm : 1 ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q → M^Q.primeFactors.card ≤ C*(Q:ℝ)^η := by
  have hm0 : 0 < M := by linarith
  obtain ⟨x,hx⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hη).eventually_ge_atTop M)
  obtain ⟨N,hN⟩ := exists_nat_gt x
  refine ⟨M^N,by positivity,?_⟩
  intro Q hQ
  let s := Q.primeFactors
  have hsmall : ∏ p ∈ s with p < N, M ≤ M^N := by
    rw [prod_const]
    have hsub : s.filter (· < N) ⊆ range N := fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    exact pow_le_pow_right₀ hm ((card_le_card hsub).trans_eq (card_range _))
  have hbig : ∏ p ∈ s with ¬p < N, M ≤ ∏ p ∈ s, (p:ℝ)^η := by
    apply le_trans (b:=∏ p ∈ s with ¬p < N, (p:ℝ)^η)
    · apply prod_le_prod₀ (fun _ _ => by linarith)
      exact fun p hp => hx p (hN.le.trans (by exact_mod_cast le_of_not_gt (mem_filter.mp hp).2))
    · apply prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _) (fun _ _ => by positivity)
      exact fun p hp _ => one_le_rpow
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le) hη.le
  rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity),← Nat.cast_prod] at hbig
  have hq : (∏ p ∈ s, p) ≤ Q := Nat.le_of_dvd hQ (Nat.prod_primeFactors_dvd _)
  rw [← prod_const,← prod_filter_mul_prod_filter_not s (· < N)]
  exact mul_le_mul hsmall (hbig.trans (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hq) hη.le)) (by positivity) (by positivity)

theorem factor_powers (f : ℤ[X]) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p^factorExponent f p) ≤
      (∏ p ∈ s, p^(gamma f p - 1))^2 * f.natDegree.factorial := by
  have hc : ∏ p ∈ s, p^factOrd p f.natDegree ∣ f.natDegree.factorial :=
    prod_prime_pow_dvd hs fun p hp =>
      ((hs p hp).pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne').mpr le_rfl
  simp only [factorExponent,pow_add,pow_mul',prod_mul_distrib,prod_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.factorial_pos _) hc)

theorem uniform_factors {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ q : ℕ, 0 < ℓ → 0 < q →
      ∏ p ∈ q.primeFactors, factor (auxiliary hi ℓ) p ≤ C*(q:ℝ)^ε := by
  obtain ⟨B,hB,hprod⟩ := equation_7_1 hi hk
  obtain ⟨C,hC,hcoeff⟩ := coeff_pow_omega _ (coefficient_one hk) he
  refine ⟨C*((B^2*h.natDegree.factorial:ℕ):ℝ),by positivity,?_⟩
  intro ℓ q hℓ hq
  let f := auxiliary hi ℓ
  have hdeg : f.natDegree = h.natDegree := auxiliary_degree hi hℓ
  have hs : ∀ p ∈ q.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hf : (∏ p ∈ q.primeFactors, p^factorExponent f p) ≤ B^2*h.natDegree.factorial := by
    apply (factor_powers f _ hs).trans
    rw [hdeg]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hprod ℓ hℓ _ hs) 2)
  change (∏ p ∈ q.primeFactors, coefficient f.natDegree * ((p^factorExponent f p:ℕ):ℝ)) ≤ _
  rw [prod_mul_distrib,prod_const,← Nat.cast_prod,hdeg,mul_right_comm C]
  exact mul_le_mul (hcoeff q hq) (by exact_mod_cast hf) (by positivity) (by positivity)

end GroupIntersective.Rice
