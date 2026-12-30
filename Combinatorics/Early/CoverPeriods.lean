import Early.CoverMatching

/-! The reduced list L′ of §3. We certify that every possible period
divides an entry, so examining divisors of the entries is sufficient. -/
open Finset
namespace Early.Cover

def periods11 : List ℕ :=
  [11,35,75,63,135,243,100,84,180,324,112,240,432,320,576,768,1024]

def dominates (k : ℕ) (L : List ℕ) : Bool :=
  (List.range 11).all fun a => (List.range 6).all fun b =>
    (List.range 3).all fun c => (List.range 2).all fun d => (List.range 2).all fun e =>
      (k < a + b*2 + c*4 + d*6 + e*10 + 1) ||
        L.any (fun M => decide ((2^a*(3^b*(5^c*(7^d*11^e)))) ∣ M))

set_option maxHeartbeats 1200000 in
theorem check_periods11 : dominates 11 periods11 := by decide +kernel

theorem check_periods4 : dominates 4 [6,8] := by decide +kernel

variable {n k : ℕ} {L : List ℕ} {S : System}

private theorem small_primes (hn : 0 < n)
    (hc : (∑ p ∈ n.primeFactors, n.factorization p * (p-1)) + 1 ≤ 11) :
    n.primeFactors ⊆ ({2,3,5,7,11} : Finset ℕ) := by
  intro p hp
  have h := single_le_sum (f := fun q => n.factorization q * (q-1))
    (fun _ _ => Nat.zero_le _) hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hp' : 1 ≤ n.factorization p :=
    (hpr.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using hd)
  have hu := Nat.le_mul_of_pos_left (p-1) hp'
  have he : p ≤ 11 := by omega
  interval_cases p <;> (try norm_num) <;> norm_num at hpr

theorem small_period (hn : 0 < n)
    (hc : (∑ p ∈ n.primeFactors, n.factorization p * (p-1)) + 1 ≤ k)
    (hk : k ≤ 11) (h : dominates k L) : ∃ M ∈ L, n ∣ M := by
  have hs := small_primes hn (hc.trans hk)
  have he (p : ℕ) (hp : p ∉ n.primeFactors) : n.factorization p = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    by_contra! hu
    exact hp (Nat.mem_primeFactors.mpr hu)
  have hm := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [prod_subset hs (fun i _ hi => by simp [he i hi])] at hm
  rw [sum_subset hs (fun i _ hi => by simp [he i hi])] at hc
  norm_num [prod_insert,sum_insert] at hm hc
  simp only [dominates,List.all_eq_true,List.mem_range] at h
  specialize h (n.factorization 2) (by omega) (n.factorization 3) (by omega)
    (n.factorization 5) (by omega) (n.factorization 7) (by omega) (n.factorization 11) (by omega)
  rw [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  obtain ⟨M,hM,hdiv⟩ := h.resolve_left (by omega)
  rw [decide_eq_true_eq] at hdiv
  exact ⟨M,hM,hm.symm ▸ hdiv⟩

theorem periods (h : Valid S) (hc : Covers S) (hm : Irredundant S) (hs : S.card ≤ k)
    (hk : k ≤ 11) (hl : dominates k L) : ∃ M ∈ L, ∀ c ∈ S, c.2 ∣ M := by
  obtain ⟨M,hM,hdiv⟩ := small_period h.period_pos ((proposition_3_1 h hc hm).trans hs) hk hl
  exact ⟨M,hM,fun _ ht => (divides_period ht).trans hdiv⟩

end Early.Cover
