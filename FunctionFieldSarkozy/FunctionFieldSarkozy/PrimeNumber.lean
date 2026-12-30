import FunctionFieldSarkozy.Fourier
import Mathlib.FieldTheory.Finite.Extension

/-! Section 2, (2.1), and the prime counts used in Section 10. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
variable (K : Type*) [Field K] [Fintype K]

def primes (n : ℕ) := (box K n).filter fun p => Irreducible p ∧ p.Monic

def degreeMass (n : ℕ) := ∑ p ∈ primes K n, p.natDegree
def J (n : ℕ) := (primes K n).card
def primeCount (n : ℕ) := ((primes K n).filter fun p => p.natDegree = n).card

variable {K} {p : K[X]} {n : ℕ}

@[simp] theorem mem_primes :
    p ∈ primes K n ↔ p.natDegree ≤ n ∧ Irreducible p ∧ p.Monic := by
  simp [primes,mem_box]

@[simp] theorem primes_zero (K : Type*) [Field K] [Fintype K] : primes K 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨ha,hb,_⟩ := mem_primes.mp hp
  exact hb.natDegree_pos.not_ge ha

theorem primes_mono {n m : ℕ} (h : n ≤ m) : primes K n ⊆ primes K m := by
  intro p hp
  obtain ⟨ha,hb⟩ := mem_primes.mp hp
  exact mem_primes.mpr ⟨ha.trans h,hb⟩

theorem mass_card (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    J K n ≤ degreeMass K n ∧ degreeMass K n ≤ n * J K n := by
  unfold J degreeMass
  constructor
  · simpa using (sum_le_sum (s := primes K n) (f:=fun _ => 1) (g:=natDegree)
      (fun p hp => (mem_primes.mp hp).2.1.natDegree_pos))
  · simpa [mul_comm] using sum_le_sum (s:=primes K n) (fun p hp => (mem_primes.mp hp).1)

/-- The Frobenius polynomial collects the primes with degree dividing n. -/
theorem frobenius (K : Type*) [Field K] [Fintype K] (hn : 0 < n) :
    ∑ p ∈ (primes K n).filter (fun p => p.natDegree ∣ n), p.natDegree =
      (Fintype.card K)^n := by
  let q := Fintype.card K
  let a : K[X] := X^(q^n) - X
  have hq : 1 < q^n := Nat.one_lt_pow hn.ne' Fintype.one_lt_card
  have hdeg : a.natDegree = q^n := by
    unfold a
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa only [natDegree_X,natDegree_X_pow] using hq),
      natDegree_X_pow]
  have h0 : a ≠ 0 := by
    intro ha
    rw [ha,natDegree_zero] at hdeg
    exact Nat.ne_of_lt ((Nat.zero_lt_one).trans hq) hdeg
  have hsep : a.Separable := by
    have hd : derivative a = -1 := by
      simp [a,q,derivative_X_pow,Nat.cast_card_eq_zero,zero_pow hn.ne']
    unfold Polynomial.Separable
    rw [hd]
    exact ⟨0,-1,by simp⟩
  let S := (normalizedFactors a).toFinset
  have he : (primes K n).filter (fun p => p.natDegree ∣ n) = S := by
    ext p
    rw [mem_filter,mem_primes,show p ∈ S ↔ _ from Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff h0]
    constructor
    · rintro ⟨⟨_,hi,hm⟩,hd⟩
      refine ⟨hi,hm,?_⟩
      simpa only [a,q,Nat.card_eq_fintype_card] using hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
    · rintro ⟨hi,hm,hd⟩
      have hh : p.natDegree ∣ n := by
        apply hi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
        rw [Nat.card_eq_fintype_card]
        exact hd
      exact ⟨⟨Nat.le_of_dvd hn hh,hi,hm⟩,hh⟩
  have hS : ∏ f ∈ S, f = (normalizedFactors a).prod := by
    have hh := (squarefree_iff_nodup_normalizedFactors h0).mp hsep.squarefree
    change (S.val.map id).prod = _
    simp only [S,Multiset.toFinset_val,hh.dedup,Multiset.map_id]
  rw [he,← natDegree_prod _ _ (fun p hp =>
    (irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero),hS]
  refine Eq.trans ?_ hdeg
  exact le_antisymm (natDegree_le_of_dvd (prod_normalizedFactors h0).dvd h0)
    (natDegree_le_of_dvd (prod_normalizedFactors h0).dvd' ((prod_normalizedFactors h0).ne_zero_iff.mpr h0))

/-- The contribution of proper divisors comes from degrees at most n/2. -/
theorem prime_error (K : Type*) [Field K] [Fintype K] (hn : 0 < n) :
    n * primeCount K n ≤ (Fintype.card K)^n ∧
    (Fintype.card K)^n ≤ n * primeCount K n + degreeMass K (n/2) := by
  let S := (primes K n).filter (fun p => p.natDegree ∣ n)
  have hS : (∑ p ∈ S, p.natDegree) = (Fintype.card K)^n := frobenius K hn
  have ht : S.filter (fun p => p.natDegree = n) = (primes K n).filter (fun p => p.natDegree = n) := by
    ext p
    simp only [S,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2]⟩,h.2⟩⟩
  have hsum : (∑ p ∈ S.filter (fun p => p.natDegree = n), p.natDegree) = n*primeCount K n := by
    rw [ht]
    rw [sum_congr rfl (fun p hp => (mem_filter.mp hp).2),sum_const,smul_eq_mul,mul_comm]
    rfl
  have hsub : S.filter (fun p => ¬p.natDegree = n) ⊆ primes K (n/2) := by
    intro p hp
    obtain ⟨hp,hne⟩ := mem_filter.mp hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hl,hi⟩ := mem_primes.mp hp
    have h := Nat.le_of_dvd (show 0 < n-p.natDegree by omega) (Nat.dvd_sub hd (dvd_refl _))
    exact mem_primes.mpr ⟨by omega,hi⟩
  rw [← sum_filter_add_sum_filter_not S (fun p => p.natDegree = n),hsum] at hS
  have hl : (∑ p ∈ S.filter (fun p => ¬p.natDegree = n), p.natDegree) ≤ degreeMass K (n/2) :=
    sum_le_sum_of_subset hsub
  omega

theorem mass_succ (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    degreeMass K (n+1) = degreeMass K n + (n+1)*primeCount K (n+1) := by
  have he : (primes K (n+1)).filter (fun p => ¬p.natDegree = n+1) = primes K n := by
    ext p
    simp only [mem_filter,mem_primes]
    exact ⟨fun h => ⟨by omega,h.1.2⟩,fun h => ⟨⟨by omega,h.2⟩,by omega⟩⟩
  unfold degreeMass primeCount
  rw [← sum_filter_add_sum_filter_not (primes K (n+1)) (fun p => p.natDegree = n+1),he]
  rw [sum_congr rfl (fun p hp => (mem_filter.mp hp).2),sum_const,smul_eq_mul,add_comm,mul_comm]

end
end FunctionFieldSarkozy.Paper
