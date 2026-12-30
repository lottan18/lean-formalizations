import LottTheorems.Cubes.Completed
import LottTheorems.Cubes.MixedFactor

/-! # Support of the unrestricted mixed mean

Equation (25) of Lemma 3.5 uses a full common period of the Ramanujan weight
and the cubic character. The two periods need not divide each other.
-/

namespace LottTheorems.Cubes
noncomputable section

/-- The mean in (24), averaged over the common period of the two factors. -/
def unrestrictedMixedMean {q : ℕ} [NeZero q] (a : ZMod q) (d : ℕ) : ℂ :=
  (∑ n ∈ Finset.range (Nat.lcm d q), (ramanujanProduct d n : ℂ) *
    ZMod.stdAddChar (a * (n : ZMod q)^3)) / (Nat.lcm d q : ℕ)

/-- Divisor expansion of the common-period mean. -/
theorem unrestrictedMixedMean_eq_divisor_sum {q d : ℕ} [NeZero q] (a : ZMod q) (hd : d ≠ 0) :
    unrestrictedMixedMean a d =
      ∑ f ∈ d.divisors, (ArithmeticFunction.moebius (d/f) : ℂ) * divisorCubicMean a f :=
  ramanujanCubicMean_lcm_eq_divisor_sum a hd

/-- When the Ramanujan conductor divides the character modulus, the common
period is already q. -/
theorem unrestrictedMixedMean_eq_rationalMixedMean {q d : ℕ} [NeZero q] (a : ZMod q)
    (hd : d ∣ q) : unrestrictedMixedMean a d = rationalMixedMean a d := by
  rw [unrestrictedMixedMean, Nat.lcm_eq_right_iff_dvd.mpr hd, rationalMixedMean,
    completeCubicMean, sum_zmod_repr]
  congr 1
  exact Finset.sum_congr rfl fun n hn => by
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]

private lemma exponent_zero {s r : ℕ} (hr : r ∉ s.primeFactors) :
    s.factorization r = 0 :=
  Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hr)

private lemma bad_prime {q d M : ℕ} (hd : d ≠ 0) (hM : M ≠ 0) (hdM : d ∣ M)
    (hbad : ¬ d ∣ completionModulus q) :
    ∃ p : M.primeFactors, (q.factorization p.val + 2)/3 < d.factorization p.val := by
  by_contra! hall
  apply hbad
  apply (Nat.factorization_le_iff_dvd hd (primeExponentProduct_ne_zero q _)).mp
  intro r
  by_cases hr : r ∈ M.primeFactors
  · have h := hall ⟨r, hr⟩
    change d.factorization r ≤ (q.factorization r + 2)/3 at h
    by_cases hrq : r ∈ q.primeFactors
    · exact h.trans_eq (primeExponentProduct_at_prime q (fun p => (q.factorization p.val+2)/3) ⟨r, hrq⟩).symm
    · rw [exponent_zero hrq] at h
      rw [show d.factorization r = 0 by omega]
      exact Nat.zero_le _
  · rw [exponent_zero (fun hrd => hr (Nat.primeFactors_mono hdM hM hrd))]
    exact Nat.zero_le _

private lemma ramanujan_modEq {n n' p m k : ℕ} (h : n ≡ n' [MOD p^m]) (hk : k ≤ m) :
    primePowerRamanujan p n k = primePowerRamanujan p n' k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [primePowerRamanujan, h.dvd_iff (pow_dvd_pow p hk),
      h.dvd_iff (pow_dvd_pow p (by omega : k ≤ m))]

private lemma extend_product {N M : ℕ} (hM : M ≠ 0) (hNM : N ∣ M)
    (w : ℕ → ℂ) (hone : ∀ r, r ∉ N.primeFactors → w r = 1) :
    (∏ p : N.primeFactors, w p.val) = ∏ p : M.primeFactors, w p.val := by
  rw [Finset.prod_coe_sort, Finset.prod_coe_sort]
  exact Finset.prod_subset (Nat.primeFactors_mono hNM hM) (fun r _ hr => hone r hr)

private lemma ramanujan_over_primes {M d : ℕ} (hM : M ≠ 0) (hdM : d ∣ M) (n : ℕ) :
    (ramanujanProduct d n : ℂ) =
      ∏ p : M.primeFactors, (primePowerRamanujan p.val n (d.factorization p.val) : ℂ) := by
  rw [ramanujanProduct, Complex.ofReal_prod]
  calc
    _ = ∏ p : d.primeFactors, (primePowerRamanujan p.val n (d.factorization p.val) : ℂ) :=
      (Finset.prod_coe_sort _ _).symm
    _ = _ := extend_product hM hdM (fun r => (primePowerRamanujan r n (d.factorization r) : ℂ)) (fun r hr => by simp [exponent_zero hr, primePowerRamanujan])

private lemma sum_product_crt {M : ℕ} [NeZero M] (f : M.primeFactors → ℕ → ℂ)
    (hf : ∀ p x y, x ≡ y [MOD p.val ^ (M.factorization p.val)] → f p x = f p y) :
    (∑ n ∈ Finset.range M, ∏ p, f p n) =
      ∏ p, ∑ n ∈ Finset.range (p.val ^ (M.factorization p.val)), f p n := by
  classical
  let m (p : M.primeFactors) := p.val ^ (M.factorization p.val)
  let (p : M.primeFactors) : NeZero (m p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let E := ZMod.equivPi M (NeZero.ne M)
  let F (p : M.primeFactors) (z : ZMod (m p)) := f p z.val
  have hcoords (n : ℕ) (p : M.primeFactors) : f p n = F p (E (n : ZMod M) p) := by
    apply hf
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact (congrFun (map_natCast E n) p).symm
  have hl (p : M.primeFactors) : (∑ z : ZMod (m p), F p z) =
      ∑ n ∈ Finset.range (m p), f p n := by
    rw [sum_zmod_repr]
    exact Finset.sum_congr rfl fun n hn => by
      simp [F, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
  calc
    _ = ∑ n ∈ Finset.range M, ∏ p, F p (E (n : ZMod M) p) :=
      Finset.sum_congr rfl (fun n _ => Finset.prod_congr rfl (fun p _ => hcoords n p))
    _ = ∑ x : ZMod M, ∏ p, F p (E x p) := (sum_zmod_repr (q := M) (fun x => ∏ p, F p (E x p))).symm
    _ = ∑ y : (p : M.primeFactors) → ZMod (m p), ∏ p, F p (y p) :=
      Equiv.sum_comp E.toEquiv (fun y => ∏ p, F p (y p))
    _ = ∏ p, ∑ z : ZMod (m p), F p z := (Fintype.prod_sum F).symm
    _ = _ := Finset.prod_congr rfl (fun p _ => hl p)

private def primePhase {M : ℕ} (p : M.primeFactors) (e : ℕ) (b : ZMod (p.val^e))
    (n : ℕ) : ℂ :=
  letI : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  ZMod.stdAddChar (b * (n : ZMod (p.val^e))^3)

private lemma phase_over_primes {q M : ℕ} [NeZero q] (hM : M ≠ 0) (hqM : q ∣ M)
    (a : ZMod q) :
    ∃ c : (p : M.primeFactors) → ZMod (p.val ^ (q.factorization p.val)),
      ∀ n : ℕ, ZMod.stdAddChar (a*(n : ZMod q)^3) =
        ∏ p, primePhase p (q.factorization p.val) (c p) n := by
  classical
  let m (p : q.primeFactors) := p.val ^ (q.factorization p.val)
  let (p : q.primeFactors) : NeZero (m p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let E := ZMod.equivPi q (NeZero.ne q)
  obtain ⟨b, _, hχ⟩ := exists_crt_unit_frequencies m E 1 isUnit_one
  let coef (p : q.primeFactors) : ZMod (m p) := b p * (a.val : ZMod (m p))
  let g (r n : ℕ) : ℂ := if hr : r ∈ q.primeFactors then
    primePhase (M := q) ⟨r, hr⟩ (q.factorization r) (coef ⟨r, hr⟩) n else 1
  let c (p : M.primeFactors) : ZMod (p.val ^ (q.factorization p.val)) :=
    if hr : p.val ∈ q.primeFactors then coef ⟨p.val, hr⟩ else 0
  refine ⟨c, fun n => ?_⟩
  have hcoords (p : q.primeFactors) (t : ℕ) : E (t : ZMod q) p = (t : ZMod (m p)) :=
    congrFun (map_natCast E t) p
  calc
    _ = ZMod.stdAddChar (1 * ((a.val*n^3 : ℕ) : ZMod q)) := by simp
    _ = ∏ p, ZMod.stdAddChar (b p * E ((a.val*n^3 : ℕ) : ZMod q) p) := hχ _
    _ = ∏ p : q.primeFactors, g p.val n := by
      apply Finset.prod_congr rfl
      intro p _
      rw [hcoords]
      simp only [g, dif_pos p.property, primePhase, coef, Nat.cast_mul, Nat.cast_pow, mul_assoc]
    _ = ∏ p : M.primeFactors, g p.val n :=
      extend_product hM hqM (fun r => g r n) (fun r hr => by simp only [g, dif_neg hr])
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      by_cases hr : p.val ∈ q.primeFactors
      · simp only [c, g, dif_pos hr, primePhase]
      · simp only [c, g, dif_neg hr, primePhase, zero_mul, AddChar.map_zero_eq_one]

/-- Equation (25). Beyond the completed modulus D(q), one local
Ramanujan factor annihilates the entire mixed mean. -/
theorem unrestrictedMixedMean_eq_zero_of_not_dvd {q d : ℕ} [NeZero q] (a : ZMod q)
    (hd : d ≠ 0) (hbad : ¬ d ∣ completionModulus q) :
    unrestrictedMixedMean a d = 0 := by
  classical
  let M := Nat.lcm d q
  have hM : M ≠ 0 := Nat.lcm_ne_zero hd (NeZero.ne q)
  let : NeZero M := ⟨hM⟩
  have hdM : d ∣ M := Nat.dvd_lcm_left d q
  have hqM : q ∣ M := Nat.dvd_lcm_right d q
  have hk (p : M.primeFactors) : d.factorization p.val ≤ M.factorization p.val :=
    (Nat.factorization_le_iff_dvd hd hM).2 hdM _
  have he (p : M.primeFactors) : q.factorization p.val ≤ M.factorization p.val :=
    (Nat.factorization_le_iff_dvd (NeZero.ne q) hM).2 hqM _
  obtain ⟨c, hφ⟩ := phase_over_primes hM hqM a
  let f (p : M.primeFactors) (n : ℕ) : ℂ :=
    (primePowerRamanujan p.val n (d.factorization p.val) : ℂ) *
      primePhase p (q.factorization p.val) (c p) n
  have hf (p : M.primeFactors) (x y : ℕ)
      (hxy : x ≡ y [MOD p.val ^ (M.factorization p.val)]) : f p x = f p y := by
    have hw := ramanujan_modEq hxy (hk p)
    have hx : (x : ZMod (p.val^(q.factorization p.val))) = (y : ZMod _) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hxy.of_dvd (pow_dvd_pow _ (he p)))
    simp only [f, hw, primePhase, hx]
  have hprod (n : ℕ) : (ramanujanProduct d n : ℂ) * ZMod.stdAddChar (a*(n : ZMod q)^3) =
      ∏ p, f p n := by
    rw [ramanujan_over_primes hM hdM, hφ, ← Finset.prod_mul_distrib]
  obtain ⟨p, hp⟩ := bad_prime hd hM hdM hbad
  let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  obtain ⟨k, hsucc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d.factorization p.val ≠ 0)
  have hloc := localMixedMean_cubic_eq_zero (p := p.val) (m := q.factorization p.val)
    (l := M.factorization p.val) (k := k) (by simpa only [hsucc] using hk p) (by simpa only [hsucc] using hp) (c p)
  have hz : (∑ n ∈ Finset.range (p.val^(M.factorization p.val)), f p n) = 0 := by
    have hp0 : (p.val : ℂ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.val.Prime)).ne_zero
    exact (div_eq_zero_iff.mp (by simpa only [f, hsucc, primePhase, localMixedMean] using hloc :
      (∑ n ∈ Finset.range (p.val^(M.factorization p.val)), f p n) /
        (p.val : ℂ)^(M.factorization p.val) = 0)).resolve_right (pow_ne_zero _ hp0)
  unfold unrestrictedMixedMean
  change (∑ n ∈ Finset.range M, _) / (M : ℂ) = 0
  simp_rw [hprod]
  rw [sum_product_crt f hf, Finset.prod_eq_zero (Finset.mem_univ p) hz, zero_div]

end
end LottTheorems.Cubes
