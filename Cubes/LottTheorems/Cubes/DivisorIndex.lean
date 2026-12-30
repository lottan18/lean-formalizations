import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # The divisor indexing in §3.4
The exponent choices at the prime powers dividing q enumerate the divisors
of D = ∏ p^⌈v_p(q)/3⌉ exactly once. We allow arbitrary cutoff exponents K.
-/
namespace LottTheorems.Cubes
noncomputable section

def primeExponentProduct (q : ℕ) (k : q.primeFactors → ℕ) : ℕ :=
  ∏ p : q.primeFactors, p.val ^ k p

theorem primeExponentProduct_ne_zero (q : ℕ) (k : q.primeFactors → ℕ) :
    primeExponentProduct q k ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun p _ =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero

private theorem exponentProduct_factorization (q : ℕ) (k : q.primeFactors → ℕ) (r : ℕ) :
    (primeExponentProduct q k).factorization r =
      ∑ p : q.primeFactors, if p.val = r then k p else 0 := by
  unfold primeExponentProduct
  rw [Nat.factorization_prod (fun p _ => pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero),
    Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [(Nat.prime_of_mem_primeFactors p.property).factorization_pow, Finsupp.single_apply]

theorem primeExponentProduct_at_prime (q : ℕ) (k : q.primeFactors → ℕ) (p : q.primeFactors) :
    (primeExponentProduct q k).factorization p.val = k p := by
  classical
  rw [exponentProduct_factorization]
  simpa using (Finset.sum_eq_single p (f := fun r : q.primeFactors => if r.val = p.val then k r else 0)
    (fun r _ hr => if_neg (fun h => hr (Subtype.ext h))) (fun hp => (hp (Finset.mem_univ p)).elim))

private theorem primeExponentProduct_off {q r : ℕ} (k : q.primeFactors → ℕ)
    (hr : r ∉ q.primeFactors) : (primeExponentProduct q k).factorization r = 0 := by
  rw [exponentProduct_factorization]
  apply Finset.sum_eq_zero
  intro p _
  have hne : p.val ≠ r := fun h => hr (h ▸ p.property)
  simp [hne]

/-- A choice 0 ≤ k_p ≤ K_p corresponds to d = ∏ p^k_p. -/
def exponentDivisorEquiv (q : ℕ) (K : q.primeFactors → ℕ) :
    ((p : q.primeFactors) → Fin (K p+1)) ≃ (primeExponentProduct q K).divisors := by
  classical
  let D := primeExponentProduct q K
  have hD : D ≠ 0 := primeExponentProduct_ne_zero _ _
  let val (k : (p : q.primeFactors) → Fin (K p+1)) := primeExponentProduct q (fun p => (k p).val)
  have hdvd (k : (p : q.primeFactors) → Fin (K p+1)) : val k ∣ D :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => pow_dvd_pow p.val (Nat.le_of_lt_succ (k p).isLt))
  have hexp (d : D.divisors) (p : q.primeFactors) : d.val.factorization p.val ≤ K p := by
    have h := ((Nat.factorization_le_iff_dvd (Nat.pos_of_mem_divisors d.property).ne' hD).2
      (Nat.dvd_of_mem_divisors d.property)) p.val
    simpa [D, primeExponentProduct_at_prime] using h
  refine ⟨fun k => ⟨val k, Nat.mem_divisors.mpr ⟨hdvd k, hD⟩⟩,
    fun d p => ⟨d.val.factorization p.val, Nat.lt_succ_of_le (hexp d p)⟩, ?_, ?_⟩
  · intro k
    funext p
    apply Fin.ext
    exact primeExponentProduct_at_prime _ _ _
  · intro d
    apply Subtype.ext
    have hd : d.val ≠ 0 := (Nat.pos_of_mem_divisors d.property).ne'
    change primeExponentProduct q (fun p => d.val.factorization p.val) = d.val
    apply Nat.factorization_inj (primeExponentProduct_ne_zero q _) hd
    ext r
    by_cases hr : r ∈ q.primeFactors
    · exact primeExponentProduct_at_prime q _ ⟨r,hr⟩
    · have h := ((Nat.factorization_le_iff_dvd hd hD).2 (Nat.dvd_of_mem_divisors d.property)) r
      have hz := primeExponentProduct_off K hr
      change d.val.factorization r ≤ D.factorization r at h
      change D.factorization r = 0 at hz
      have hz' : d.val.factorization r = 0 := by omega
      exact (primeExponentProduct_off _ hr).trans hz'.symm

/-- The equality used when moving from exponent tuples to the divisor sum in (29). -/
theorem sum_exponents_eq_divisors {α : Type*} [AddCommMonoid α]
    (q : ℕ) (K : q.primeFactors → ℕ) (F : ℕ → α) :
    (∑ k : (p : q.primeFactors) → Fin (K p+1), F (primeExponentProduct q (fun p => (k p).val))) =
      ∑ d ∈ (primeExponentProduct q K).divisors, F d := by
  classical
  exact ((exponentDivisorEquiv q K).sum_comp (fun d => F d.val)).trans
    (Finset.sum_coe_sort _ _)

/-- A prime-power product over p | d may be evaluated over p | q when all
missing levels have value 1. This applies to b_d and to c_d(n) in (29). -/
theorem primeExponentProduct_factors {G : Type*} [CommMonoid G]
    (q : ℕ) (k : q.primeFactors → ℕ) (g : ℕ → ℕ → G) (g₀ : ∀ p, g p 0 = 1) :
    (∏ r ∈ (primeExponentProduct q k).primeFactors,
      g r ((primeExponentProduct q k).factorization r)) =
      ∏ p : q.primeFactors, g p.val (k p) := by
  classical
  let n := primeExponentProduct q k
  have hn : n ≠ 0 := primeExponentProduct_ne_zero _ _
  have hsub : n.primeFactors ⊆ q.primeFactors := by
    intro r hr
    by_contra h
    have hpos := (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hr)
    have hzero := primeExponentProduct_off k h
    change n.factorization r = 0 at hzero
    omega
  change (∏ r ∈ n.primeFactors, g r (n.factorization r)) = _
  calc
    _ = ∏ r ∈ q.primeFactors, g r (n.factorization r) := by
      apply Finset.prod_subset hsub
      intro r _ hr
      have hz : n.factorization r = 0 := Finsupp.notMem_support_iff.mp
        (by simpa only [Nat.support_factorization] using hr)
      rw [hz, g₀]
    _ = ∏ p : q.primeFactors, g p.val (n.factorization p.val) :=
      (Finset.prod_coe_sort _ _).symm
    _ = _ := Finset.prod_congr rfl fun p _ =>
      congrArg (g p.val) (primeExponentProduct_at_prime q k p)

end
end LottTheorems.Cubes
