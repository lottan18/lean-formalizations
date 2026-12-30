import FunctionFieldSarkozy.PrimeNumber

/-! Explicit estimates for the two sums of primes in Section 10. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical Topology
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

theorem mass_upper (n : ℕ) :
    (Fintype.card K - 1) * degreeMass K n ≤ Fintype.card K ^ (n+1) := by
  let q := Fintype.card K
  have hq : 1 ≤ q := Fintype.card_pos
  induction n with
  | zero => simp [degreeMass]
  | succ n ih =>
    rw [mass_succ,mul_add]
    apply (Nat.add_le_add ih (Nat.mul_le_mul_left _ (prime_error K (Nat.succ_pos n)).1)).trans
    change q^(n+1) + (q-1)*q^(n+1) ≤ q^(n+1+1)
    rw [← one_add_mul,Nat.add_sub_of_le hq,pow_succ' q (n+1)]

theorem pnt (n : ℕ) (hn : 0 < n) :
    n * primeCount K n ≤ (Fintype.card K)^n ∧
    (Fintype.card K)^n ≤ n * primeCount K n + (Fintype.card K)^(n/2+1) := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have h := mass_upper K (n/2)
  have h' := Nat.le_mul_of_pos_left (degreeMass K (n/2)) (Nat.sub_pos_of_lt hq)
  exact ⟨(prime_error K hn).1,(prime_error K hn).2.trans (Nat.add_le_add_left (h'.trans h) _)⟩

theorem mass_lower (n : ℕ) :
    Fintype.card K ^ (n+1) ≤ (Fintype.card K - 1) * degreeMass K n +
      Fintype.card K + n * Fintype.card K ^ (n/2+1) := by
  let q := Fintype.card K
  have hq : 1 ≤ q := Fintype.card_pos
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (prime_error K (Nat.succ_pos n)).2
    have hh := (Nat.mul_le_mul_left (q-1) h)
    rw [mul_add] at hh
    have he := mass_upper K ((n+1)/2)
    have hm := Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by omega : 0 < q)
      (by omega : n/2+1 ≤ (n+1)/2+1))
    rw [mass_succ,mul_add]
    change q^(n+1+1) ≤ (q-1)*degreeMass K n + (q-1)*((n+1)*primeCount K (n+1)) +
      q + (n+1)*q^((n+1)/2+1)
    rw [show q^(n+1+1) = q^(n+1) + (q-1)*q^(n+1) by
      rw [← one_add_mul,Nat.add_sub_of_le hq,pow_succ' q (n+1)],
        add_mul (n:ℕ) 1 (q^((n+1)/2+1)),one_mul]
    simp only [Nat.succ_eq_add_one] at hh
    unfold q at *
    omega

theorem count_upper (n : ℕ) :
    n * J K n ≤ 2 * degreeMass K n + n * degreeMass K (n/2) := by
  let S := (primes K n).filter (fun p => p.natDegree ≤ n/2)
  have hs : S ⊆ primes K (n/2) := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact mem_primes.mpr ⟨h,(mem_primes.mp hp).2⟩
  have hb : ∑ p ∈ primes K n, n ≤ ∑ p ∈ primes K n,
      (2*p.natDegree + if p.natDegree ≤ n/2 then n else 0) :=
    sum_le_sum fun p _ => by split <;> omega
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hb
  have ht := card_le_card hs
  change S.card ≤ J K (n/2) at ht
  unfold J degreeMass
  rw [mul_comm n (primes K n).card]
  refine hb.trans (Nat.add_le_add_left ?_ _)
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (ht.trans (mass_card K _).1)

end
end FunctionFieldSarkozy.Paper
