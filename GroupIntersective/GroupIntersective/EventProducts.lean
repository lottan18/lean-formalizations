import GroupIntersective.Fundamental
import PaperLib.NumberTheory.Sieve.FundamentalLemma

/-! Encoding the events of Lemma A.1 by squarefree integers.
For each n take the product of precisely those p < z for which n ∈ E p.
This allows arbitrary sets E p in the finite-sequence version of the
fundamental lemma formalized by Google DeepMind. -/
noncomputable section
open Finset Real
open scoped Classical
namespace GroupIntersective.Sieve

theorem prod_squarefree {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have h := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hs' := ih ht
    rw [prod_insert hp, Nat.squarefree_mul_iff]
    refine ⟨h.coprime_iff_not_dvd.mpr ?_,h.prime.squarefree,hs'⟩
    intro hdiv
    have he := Nat.mem_primeFactors.mpr ⟨h,hdiv,hs'.ne_zero⟩
    rw [Nat.primeFactors_prod ht] at he
    exact hp he

def primeProduct (z : ℝ) : ℕ := ∏ p ∈ below z, p

def eventProduct (E : ℕ → Set ℤ) (z : ℝ) (n : ℤ) : ℕ :=
  ∏ p ∈ (below z).filter (fun p => n ∈ E p), p

theorem primeProduct_sq (z : ℝ) : Squarefree (primeProduct z) :=
  prod_squarefree fun _ h => (mem_below.mp h).1

@[simp] theorem primeProduct_factors (z : ℝ) : (primeProduct z).primeFactors = below z :=
  Nat.primeFactors_prod fun _ h => (mem_below.mp h).1

theorem eventProduct_factors (E : ℕ → Set ℤ) (z : ℝ) (n : ℤ) :
    (eventProduct E z n).primeFactors = (below z).filter (fun p => n ∈ E p) :=
  Nat.primeFactors_prod fun _ h => (mem_below.mp (mem_filter.mp h).1).1

theorem eventProduct_dvd (E : ℕ → Set ℤ) (z : ℝ) (n : ℤ) :
    eventProduct E z n ∣ primeProduct z :=
  prod_dvd_prod_of_subset _ _ (fun p => p) (filter_subset _ _)

theorem eventProduct_joint (E : ℕ → Set ℤ) (z : ℝ) (n : ℤ) {d : ℕ}
    (hd : d ∣ primeProduct z) : d ∣ eventProduct E z n ↔ joint E d n := by
  have hs := (primeProduct_sq z).squarefree_of_dvd hd
  have ht := (primeProduct_sq z).squarefree_of_dvd (eventProduct_dvd E z n)
  constructor
  · intro h p hp
    have he := Nat.primeFactors_mono h ht.ne_zero hp
    rw [eventProduct_factors] at he
    exact (mem_filter.mp he).2
  · intro h
    have he := Nat.primeFactors_mono hd (primeProduct_sq z).ne_zero
    rw [primeProduct_factors] at he
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact prod_dvd_prod_of_subset _ _ (fun p => p) fun p hp =>
      mem_filter.mpr ⟨he hp,h p hp⟩

theorem eventProduct_sifted (E : ℕ → Set ℤ) (z : ℝ) (n : ℤ) :
    Nat.gcd (eventProduct E z n) (primeProduct z) = 1 ↔ sifted E z n := by
  rw [Nat.gcd_eq_left (eventProduct_dvd E z n)]
  constructor
  · intro he p hp hn
    have hm := eventProduct_factors E z n
    rw [he,Nat.primeFactors_one] at hm
    exact notMem_empty p (hm.symm ▸ (mem_filter.mpr ⟨hp,hn⟩))
  · intro h
    have he : (below z).filter (fun p => n ∈ E p) = ∅ :=
      filter_eq_empty_iff.mpr h
    rw [eventProduct,he,prod_empty]

@[simp] theorem primeMass_prime (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    primeMass g p = g p := by rw [primeMass,hp.primeFactors,prod_singleton]

theorem primeMass_multiplicative (g : ℕ → ℝ) (z : ℝ) :
    Nat.IsMultiplicativeOnDivisors (primeProduct z) (primeMass g) := by
  refine ⟨by simp [primeMass],?_⟩
  intro a b ha hb hc
  have ha' := ((primeProduct_sq z).squarefree_of_dvd ha).ne_zero
  have hb' := ((primeProduct_sq z).squarefree_of_dvd hb).ne_zero
  rw [primeMass,primeMass,primeMass,Nat.primeFactors_mul ha' hb',
    prod_union hc.disjoint_primeFactors]
end GroupIntersective.Sieve
