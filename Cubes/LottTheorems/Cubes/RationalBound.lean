import LottTheorems.Cubes.Completed
import LottTheorems.Cubes.MixedFactor

/-! # Truncating the completed rational sum in Proposition 3.4

For every d dividing the completed modulus D(q), the mixed mean in (24)
has norm at most 2^ω(d). Together with (29) this gives the lower bound for
the truncated divisor sum over d | D(q).
-/
namespace LottTheorems.Cubes
noncomputable section

private lemma ramanujan_congr {n n' p m k : ℕ} (h : n ≡ n' [MOD p^m]) (hk : k ≤ m) :
    primePowerRamanujan p n k = primePowerRamanujan p n' k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [primePowerRamanujan, h.dvd_iff (pow_dvd_pow p hk),
      h.dvd_iff (pow_dvd_pow p (by omega : k ≤ m))]

private lemma norm_local_ramanujan {p m k : ℕ} [Fact p.Prime] (hk : k ≤ m)
    (b : ZMod (p^m)) :
    ‖completeCubicMean b (fun x => (primePowerRamanujan p x.val k : ℂ))‖ ≤
      (if k = 0 then 1 else 2 : ℝ) := by
  let phase (n : ℕ) : ℂ := ZMod.stdAddChar (b*(n : ZMod (p^m))^3)
  have hu (n : ℕ) : ‖phase n‖ ≤ 1 := (Circle.norm_coe _).le
  have he : completeCubicMean b (fun x => (primePowerRamanujan p x.val k : ℂ)) =
      localMixedMean p m k phase := by
    rw [completeCubicMean, sum_zmod_repr, localMixedMean, Nat.cast_pow]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by simp [phase, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
  rw [he]
  cases k with
  | zero =>
    simpa [localMixedMean, multiplePhaseMean, primePowerRamanujan] using
      norm_multiplePhaseMean_le_one (Fact.out (p := p.Prime)).pos m 0 phase hu
  | succ k =>
    simpa using norm_localMixedMean_succ_le (Fact.out (p := p.Prime)).pos hk phase hu

theorem norm_rationalMixedMean_le {q d : ℕ} [NeZero q] (hd : d ∣ q)
    (a : ZMod q) (ha : IsUnit a) :
    ‖rationalMixedMean a d‖ ≤ (2 : ℝ)^d.primeFactors.card := by
  classical
  have hd0 : d ≠ 0 := by rintro rfl; exact NeZero.ne q (by simpa using hd)
  let m (p : q.primeFactors) := p.val ^ (q.factorization p.val)
  let (p : q.primeFactors) : NeZero (m p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let E := ZMod.equivPi q (NeZero.ne q)
  let w (p : q.primeFactors) (z : ZMod (m p)) : ℂ :=
    primePowerRamanujan p.val z.val (d.factorization p.val)
  have hk (r : ℕ) : d.factorization r ≤ q.factorization r :=
    (Nat.factorization_le_iff_dvd hd0 (NeZero.ne q)).2 hd r
  have hsub := Nat.primeFactors_mono hd (NeZero.ne q)
  have hzero (r : ℕ) (hr : r ∉ d.primeFactors) : d.factorization r = 0 :=
    Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hr)
  obtain ⟨b, _, hfac⟩ := completeCubicMean_crt m E a ha w
  have hrewrite : rationalMixedMean a d = completeCubicMean a (fun x => ∏ p, w p (E x p)) := by
    unfold rationalMixedMean
    apply congrArg (completeCubicMean a)
    funext x
    rw [ramanujanProduct, Complex.ofReal_prod]
    calc
      _ = ∏ r ∈ q.primeFactors, (primePowerRamanujan r x.val (d.factorization r) : ℂ) := by
        apply Finset.prod_subset hsub
        intro r _ hr
        simp [hzero r hr, primePowerRamanujan]
      _ = ∏ p : q.primeFactors, (primePowerRamanujan p.val x.val (d.factorization p.val) : ℂ) :=
        (Finset.prod_coe_sort _ _).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p _
        have hres : (x.val : ZMod (m p)) = E x p := by
          have ht := congrFun (map_natCast E x.val) p
          simpa using ht.symm
        have hc : x.val ≡ (E x p).val [MOD m p] :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hres)
        exact congrArg Complex.ofReal (ramanujan_congr hc (hk p.val))
  rw [hrewrite, hfac, norm_prod]
  let c (r : ℕ) : ℝ := if r ∈ d.primeFactors then 2 else 1
  calc
    _ ≤ ∏ p : q.primeFactors, c p.val := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro p _
      let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      have h := norm_local_ramanujan (hk p.val) (b p)
      by_cases hp : p.val ∈ d.primeFactors
      · have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hd0
            (Nat.dvd_of_mem_primeFactors hp)
        simpa only [w, c, if_pos hp, if_neg hpos.ne'] using h
      · have hbase : (if d.factorization p.val = 0 then (1 : ℝ) else 2) = 1 :=
          if_pos (hzero p.val hp)
        simp only [hbase] at h
        simpa only [w, c, if_neg hp] using h
    _ = ∏ r ∈ q.primeFactors, c r := Finset.prod_coe_sort _ _
    _ = ∏ r ∈ d.primeFactors, c r :=
      (Finset.prod_subset hsub (fun r _ hr => if_neg hr)).symm
    _ = _ := by
      calc
        _ = ∏ _r ∈ d.primeFactors, (2 : ℝ) :=
          Finset.prod_congr rfl (fun r hr => if_pos hr)
        _ = _ := by simp

theorem truncated_rational_sum_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
      ∀ R : ℝ, 1 ≤ R → -(R⁻¹*C*(q : ℝ)^ε) ≤
        ∑ d ∈ (completionModulus q).divisors with R⁻¹ ≤ coefficient d,
          coefficient d * (rationalMixedMean a d).re := by
  obtain ⟨C, hC, h⟩ := coefficient_truncation_estimate ε hε
  refine ⟨C, hC, ?_⟩
  intro q _ a ha R hR
  have hD := completionModulus_dvd (NeZero.ne q)
  apply h _ q (NeZero.ne q) hD R hR _ _ (completed_divisor_sum_nonneg a ha)
  intro d hd
  exact (Complex.abs_re_le_norm _).trans
    (norm_rationalMixedMean_le ((Nat.dvd_of_mem_divisors hd).trans hD) a ha)

end
end LottTheorems.Cubes
