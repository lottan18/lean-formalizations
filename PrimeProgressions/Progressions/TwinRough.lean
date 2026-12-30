import Progressions.Statements
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Fintype.BigOperators

/-!
# Squarefree divisor counts on the rough set

Each prime dividing a shifted integer exceeds n^ε and the shifted
integer is at most n². Its squarefree divisors therefore inject into
a powerset of bounded size. This count also bounds the square of a
Maynard divisor sum for any uniformly bounded choice of coefficients.
-/

open Finset Real
open scoped Classical
noncomputable section
namespace Progressions.Twins

variable {H : Finset ℕ} {n h m d : ℕ} {ε : ℝ}

def squarefreeDivisors (m : ℕ) : Finset ℕ := m.divisors.filter Squarefree

theorem mem_squarefreeDivisors (hm : 0 < m) :
    d ∈ squarefreeDivisors m ↔ d ∣ m ∧ Squarefree d := by
  simp only [squarefreeDivisors, mem_filter, Nat.mem_divisors, hm.ne',
    ne_eq, not_false_eq_true, and_true]

theorem squarefreeDivisors_card (hm : 0 < m) :
    (squarefreeDivisors m).card ≤ 2 ^ m.primeFactors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn Nat.primeFactors
  · intro a ha
    exact mem_powerset.mpr
      (Nat.primeFactors_mono ((mem_squarefreeDivisors hm).mp ha).1 hm.ne')
  · intro a ha b hb he
    calc
      a = ∏ p ∈ a.primeFactors, p :=
        (Nat.prod_primeFactors_of_squarefree ((mem_squarefreeDivisors hm).mp ha).2).symm
      _ = ∏ p ∈ b.primeFactors, p := by rw [he]
      _ = b := Nat.prod_primeFactors_of_squarefree ((mem_squarefreeDivisors hm).mp hb).2

theorem Rough.primeFactors_card (hr : Rough m ((n:ℝ)^ε))
    (he : 0 < ε) (hn : 2 ≤ n) (hm : 0 < m) (hu : m ≤ n^2) :
    m.primeFactors.card ≤ ⌈2/ε⌉₊ := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : ((n:ℝ)^ε)^m.primeFactors.card ≤ m := by
    rw [← prod_const]
    apply le_trans (b := ∏ p ∈ m.primeFactors, (p:ℝ))
    · refine prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
      obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
      exact (hr p hpr hpd).le
    · rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
  have hx : ε * (m.primeFactors.card:ℝ) ≤ 2 := by
    by_contra! h
    have h₁ := rpow_lt_rpow_of_exponent_lt hn' h
    rw [Real.rpow_two,Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)] at h₁
    exact (not_lt_of_ge (hp.trans (by exact_mod_cast hu))) h₁
  have hc : (m.primeFactors.card:ℝ) ≤ 2/ε := (le_div_iff₀ he).mpr (by rwa [mul_comm])
  exact Nat.cast_le.mp (hc.trans (Nat.le_ceil _))

theorem Rough.shift_divisors (hr : Rough (∏ t ∈ H, (n+t)) ((n:ℝ)^ε))
    (he : 0 < ε) (hn : 2 ≤ n) (hH : H.sup id ≤ n) (hh : h ∈ H) :
    (squarefreeDivisors (n+h)).card ≤ 2^⌈2/ε⌉₊ := by
  have h₁ : h ≤ n := (le_sup (f := id) hh).trans hH
  have hp : 0 < n+h := by omega
  have hu : n+h ≤ n^2 := by nlinarith
  have hs : Rough (n+h) ((n:ℝ)^ε) := fun p hpr hpd =>
    hr p hpr (hpd.trans (dvd_prod_of_mem (fun t => n+t) hh))
  exact (squarefreeDivisors_card hp).trans
    (Nat.pow_le_pow_right (by decide) (hs.primeFactors_card he hn hp hu))

variable {ι : Type*} [Fintype ι]

def squarefreeTuples (n : ℕ) (a : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun i => squarefreeDivisors (n+a i)

theorem mem_squarefreeTuples (hn : 0 < n) {a D : ι → ℕ} :
    D ∈ squarefreeTuples n a ↔ ∀ i, D i ∣ n+a i ∧ Squarefree (D i) := by
  simp only [squarefreeTuples,Fintype.mem_piFinset,mem_squarefreeDivisors (Nat.add_pos_left hn _)]

theorem Rough.tuple_card (hr : Rough (∏ t ∈ H, (n+t)) ((n:ℝ)^ε))
    (he : 0 < ε) (hn : 2 ≤ n) (hH : H.sup id ≤ n)
    (a : ι → ℕ) (ha : ∀ i, a i ∈ H) :
    (squarefreeTuples n a).card ≤ (2^⌈2/ε⌉₊)^Fintype.card ι := by
  rw [squarefreeTuples,Fintype.card_piFinset,← card_univ,← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
    hr.shift_divisors he hn hH (ha i)

theorem Rough.tuple_card_H (hr : Rough (∏ t ∈ H, (n+t)) ((n:ℝ)^ε))
    (he : 0 < ε) (hn : 2 ≤ n) (hH : H.sup id ≤ n) :
    (squarefreeTuples n (fun t : H => t.val)).card ≤ (2^⌈2/ε⌉₊)^H.card := by
  simpa only [Fintype.card_coe] using hr.tuple_card he hn hH
    (fun t : H => t.val) (fun t => t.property)


/-- A restriction on the product of the divisors or a coprimality
condition can only decrease the number of surviving terms. -/
theorem Rough.support_card (hr : Rough (∏ t ∈ H, (n+t)) ((n:ℝ)^ε))
    (he : 0 < ε) (hn : 2 ≤ n) (hH : H.sup id ≤ n)
    (a : ι → ℕ) (ha : ∀ i, a i ∈ H) (S : Finset (ι → ℕ))
    (hs : ∀ D ∈ S, ∀ i, D i ∣ n+a i ∧ Squarefree (D i)) :
    S.card ≤ (2^⌈2/ε⌉₊)^Fintype.card ι := by
  refine (card_le_card ?_).trans (hr.tuple_card he hn hH a ha)
  exact fun D hD => (mem_squarefreeTuples (by omega : 0 < n)).mpr (hs D hD)

/-- Pointwise bound for a squared divisor sum. Only terms contributing
to the sum are required to be supported on squarefree divisor tuples. -/
theorem Rough.square_bound (hr : Rough (∏ t ∈ H, (n+t)) ((n:ℝ)^ε))
    (he : 0 < ε) (hn : 2 ≤ n) (hH : H.sup id ≤ n)
    (a : ι → ℕ) (ha : ∀ i, a i ∈ H)
    (S : Finset (ι → ℕ)) (f : (ι → ℕ) → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ D ∈ S, f D ≠ 0 → ∀ i, D i ∣ n+a i ∧ Squarefree (D i))
    (hf : ∀ D ∈ S, |f D| ≤ B) :
    (∑ D ∈ S, f D)^2 ≤ (((2:ℝ)^⌈2/ε⌉₊)^Fintype.card ι * B)^2 := by
  let U := S.filter (fun D => f D ≠ 0)
  have hu : U ⊆ S := filter_subset _ _
  have hc := hr.support_card he hn hH a ha U fun D hD =>
    hs D (mem_filter.mp hD).1 (mem_filter.mp hD).2
  have heq : ∑ D ∈ U, f D = ∑ D ∈ S, f D :=
    sum_subset hu (fun D hD hnD => by_contra fun hz => hnD (mem_filter.mpr ⟨hD,hz⟩))
  rw [← heq,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g := fun _ => B) fun D hD => hf D (hu hD)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb

end Progressions.Twins
