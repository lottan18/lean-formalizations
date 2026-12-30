import GroupIntersective.Sieve

/-! The factorization Q = Q′Q″ in the proof of Lemma 7.4.
Use the same set of primes where the completion changed v_p(q). -/
noncomputable section
open Polynomial Finset
namespace GroupIntersective

def originalPart (f : ℤ[X]) (U : ℝ) (q : ℕ) : ℕ :=
  ∏ p ∈ deficient f U q, p ^ q.factorization p

def raisedPart (f : ℤ[X]) (U : ℝ) (q : ℕ) : ℕ :=
  ∏ p ∈ deficient f U q, p ^ gamma f p

def unchangedPart (f : ℤ[X]) (U : ℝ) (q : ℕ) : ℕ :=
  q / originalPart f U q

variable {f : ℤ[X]} {U : ℝ} {q : ℕ}

theorem raised_eq (f : ℤ[X]) (U : ℝ) (q : ℕ) :
    raisedPart f U q = originalPart f U q * correction f U q := by
  rw [raisedPart,originalPart,correction,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  rw [← pow_add,Nat.add_sub_of_le (mem_filter.mp hp).2.2.le]

theorem original_dvd (hq : 0 < q) : originalPart f U q ∣ q :=
  prod_prime_pow_dvd (fun _ hp => prime_of_deficient hp)
    fun _ hp => ((prime_of_deficient hp).pow_dvd_iff_le_factorization hq.ne').mpr le_rfl

theorem original_mul_unchanged (hq : 0 < q) :
    originalPart f U q * unchangedPart f U q = q :=
  Nat.mul_div_cancel' (original_dvd hq)

theorem raised_mul_unchanged (hq : 0 < q) :
    raisedPart f U q * unchangedPart f U q = sharp f U q := by
  rw [raised_eq,mul_right_comm,original_mul_unchanged hq,sharp]

theorem unchanged_dvd (hq : 0 < q) : unchangedPart f U q ∣ q :=
  dvd_of_mul_left_eq _ (original_mul_unchanged hq)

theorem raised_pos (f : ℤ[X]) (U : ℝ) (q : ℕ) : 0 < raisedPart f U q :=
  prod_pos fun _ hp => pow_pos (prime_of_deficient hp).pos _

theorem unchanged_pos (hq : 0 < q) : 0 < unchangedPart f U q :=
  Nat.pos_of_dvd_of_pos (unchanged_dvd hq) hq

theorem raised_coprime_unchanged (hq : 0 < q) :
    Nat.Coprime (raisedPart f U q) (unchangedPart f U q) := by
  apply Nat.coprime_of_dvd
  intro p hp hd hu
  unfold raisedPart at hd
  obtain ⟨r,hr,hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have he := (Nat.dvd_prime (prime_of_deficient hr)).mp (hp.dvd_of_dvd_pow hpr)
  have her := he.resolve_left hp.ne_one
  subst r
  have hpow : p ^ q.factorization p ∣ originalPart f U q :=
    dvd_prod_of_mem (fun t => t ^ q.factorization t) hr
  have hdv := mul_dvd_mul hpow hu
  rw [← pow_succ,original_mul_unchanged hq,hp.pow_dvd_iff_le_factorization hq.ne'] at hdv
  omega

theorem coprime_lift {a : ℤ} (hq : 0 < q) (ha : IsCoprime a (q:ℤ)) :
    IsCoprime (a * (correction f U q:ℤ)) (unchangedPart f U q:ℤ) := by
  have hc : Nat.Coprime (correction f U q) (unchangedPart f U q) := by
    have ht := raised_coprime_unchanged (f:=f) (U:=U) hq
    rw [raised_eq,Nat.coprime_mul_iff_left] at ht
    exact ht.2
  exact (ha.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr (unchanged_dvd hq))).mul_left
    hc.isCoprime

theorem equation_7_5 {h : ℤ[X]} (hi : IsIntersective h) (hd : 2 ≤ h.natDegree) :
    ∃ M : ℕ, 0 < M ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ U : ℝ, ∀ q : ℕ,
      raisedPart (auxiliary hi ℓ) U q ≤ M := by
  obtain ⟨B,hB,hp⟩ := equation_7_1 hi hd
  refine ⟨B^2,by positivity,?_⟩
  intro ℓ hℓ U q
  apply le_trans _ (Nat.pow_le_pow_left
    (hp ℓ hℓ (deficient (auxiliary hi ℓ) U q) (fun _ hr => prime_of_deficient hr)) 2)
  rw [← prod_pow]
  apply prod_le_prod'
  intro p hr
  rw [← pow_mul]
  apply pow_le_pow_right₀ (prime_of_deficient hr).one_le
  have h1 := (mem_filter.mp hr).2
  omega

end GroupIntersective
