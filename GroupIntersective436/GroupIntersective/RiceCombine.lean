import GroupIntersective.Rice

/-! # Product of the local bounds under CRT

At each prime power the numerator can change by a unit. We retain
coprimality on both factors when applying the factorization of §7. -/
noncomputable section
open Polynomial Finset Real
open scoped Classical
namespace GroupIntersective.Rice
variable {p q : ℕ} {a : ℤ} {f : ℤ[X]} {U : ℝ}

theorem crt_product (θ : ℝ) (L : ℕ → ℝ) (hL : ∀ p, 0 ≤ L p)
    (d : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (h : ∀ p ∈ s, ∀ b : ℤ, IsCoprime b ((p^d p:ℕ):ℤ) →
      ‖completeSum f U b (p^d p)‖ ≤ L p * ((p^d p:ℕ):ℝ)^θ)
    (ha : IsCoprime a ((∏ p ∈ s, p^d p:ℕ):ℤ)) :
    ‖completeSum f U a (∏ p ∈ s, p^d p)‖ ≤ (∏ p ∈ s, L p)*((∏ p ∈ s, p^d p:ℕ):ℝ)^θ := by
  induction s using Finset.induction_on generalizing a with
  | empty => simpa using completeSum_trivial f U a one_pos
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    let m := p^d p
    let n := ∏ r ∈ s, r^d r
    have hm : 0 < m := pow_pos hp.pos _
    have hn' : 0 < n := prod_pos fun r hr => pow_pos (hs' r hr).pos _
    have hmn : m.Coprime n := Nat.Coprime.prod_right fun r hr =>
      Nat.coprime_pow_primes _ _ hp (hs' r hr) (by rintro rfl; contradiction)
    obtain ⟨u,v,huv⟩ := hmn.isCoprime
    have hu : IsCoprime u (n:ℤ) := ⟨m,v,by rw [mul_comm (m:ℤ)]; exact huv⟩
    have hv : IsCoprime v (m:ℤ) := ⟨n,u,by rw [mul_comm (n:ℤ),add_comm]; exact huv⟩
    rw [prod_insert hn,Nat.cast_mul] at ha
    have hv' := hv.mul_left (ha.of_isCoprime_of_dvd_right (dvd_mul_right (m:ℤ) (n:ℤ)))
    have hu' := hu.mul_left (ha.of_isCoprime_of_dvd_right (dvd_mul_left (n:ℤ) (m:ℤ)))
    rw [prod_insert hn,prod_insert hn,completeSum_mul hmn hm hn' huv,norm_mul,Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
    apply (mul_le_mul (h p (mem_insert_self _ _) (v*a) hv')
      (ih hs' (fun r hr => h r (mem_insert_of_mem hr)) hu') (norm_nonneg _)
      (mul_nonneg (hL p) (by positivity))).trans
    exact le_of_eq (mul_mul_mul_comm _ _ _ _)

theorem complete_of_local (θ : ℝ) (L : ℕ → ℝ) (hL : ∀ p, 0 ≤ L p)
    (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (h : ∀ p ∈ q.primeFactors, ∀ n : ℕ, 0 < n → ∀ b : ℤ, IsCoprime b ((p^n:ℕ):ℤ) →
      ‖completeSum f U b (p^n)‖ ≤ L p * ((p^n:ℕ):ℝ)^θ) :
    ‖completeSum f U a q‖ ≤ (∏ p ∈ q.primeFactors, L p)*(q:ℝ)^θ := by
  have he : q = ∏ p ∈ q.primeFactors, p^q.factorization p :=
    Nat.prod_primeFactors_pow_factorization hq.ne'
  have hd (p : ℕ) (hp : p ∈ q.primeFactors) : 0 < q.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hq.ne'
      (Nat.mem_primeFactors.mp hp).2.1
  have ht := crt_product θ L hL q.factorization q.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp => h p hp _ (hd p hp)) (a:=a) (by rwa [← he])
  rwa [← he] at ht

end GroupIntersective.Rice
