import GroupIntersective.CubeEuler

/-! The factorization q=q*q′ before Lemma 12.1, including the small
prime component, the large primes, and divisibility by the enlarged
modulus used in (12.7). -/
noncomputable section
open Real Finset
namespace GroupIntersective.Sparse

def component (q : ℕ) (P : Finset ℕ) := ∏ p ∈ P, p^q.factorization p
def heavy (q : ℕ) := q.primeFactors.filter (fun p : ℕ => 3 ≤ q.factorization p)
def light (q : ℕ) := q.primeFactors.filter (fun p : ℕ => ¬3 ≤ q.factorization p)
def star (q : ℕ) := component q (heavy q)
def rest (q : ℕ) := component q (light q)
def small (q : ℕ) (B : ℝ) := (light q).filter (fun p : ℕ => (p:ℝ) ≤ B)
def large (q : ℕ) (B : ℝ) := (light q).filter (fun p : ℕ => ¬(p:ℝ) ≤ B)
def initial (q : ℕ) (B : ℝ) := component q (small q B)
def kappa (q : ℕ) (B : ℝ) := (large q B).card + 1
def firstModulus (t : ℕ) (B : ℝ) := t * ∏ p ∈ smallPrimes B, p^2
def secondModulus (q : ℕ) (B : ℝ) := ∏ p ∈ large q B, p^2

variable {q p : ℕ} {B : ℝ}

theorem component_pos {P : Finset ℕ} (hP : P ⊆ q.primeFactors) : 0 < component q P :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (hP hp)).pos _

theorem component_dvd_prime {P : Finset ℕ} (hP : P ⊆ q.primeFactors) (hp : p.Prime) :
    p ∣ component q P ↔ p ∈ P := by
  constructor
  · intro h
    obtain ⟨r,hr,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have he := ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors (hP hr))).mp
      (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one
    exact he.symm ▸ hr
  · intro h
    have hv : q.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
      (by rw [Nat.support_factorization]; exact hP h)
    exact (dvd_pow_self p hv).trans (dvd_prod_of_mem (fun r => r^q.factorization r) h)

theorem split (hq : 0 < q) : star q * rest q = q := by
  rw [star,rest,component,component,heavy,light,prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hq.ne').symm

theorem split_rest (q : ℕ) (B : ℝ) :
    initial q B * component q (large q B) = rest q := by
  rw [initial,rest]; unfold component; rw [small,large,prod_filter_mul_prod_filter_not]

theorem star_full (q : ℕ) : CubeFull (star q) := by
  have hs : heavy q ⊆ q.primeFactors := filter_subset _ _
  have hn : 0 < star q := component_pos hs
  refine ⟨hn.ne',?_⟩
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hm := (component_dvd_prime hs hp').mp (Nat.mem_primeFactors.mp hp).2.1
  apply (hp'.pow_dvd_iff_le_factorization hn.ne').mp
  exact (pow_dvd_pow p (mem_filter.mp hm).2).trans
    (dvd_prod_of_mem (fun r => r^q.factorization r) hm)

theorem coprime (q : ℕ) : (star q).Coprime (rest q) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hm := (component_dvd_prime (show heavy q ⊆ q.primeFactors from filter_subset _ _) hp).mp h1
  have hr := (component_dvd_prime (show light q ⊆ q.primeFactors from filter_subset _ _) hp).mp h2
  exact (mem_filter.mp hr).2 (mem_filter.mp hm).2

theorem light_data (h : p ∈ light q) :
    p.Prime ∧ p ∣ q ∧ 1 ≤ q.factorization p ∧ q.factorization p ≤ 2 := by
  obtain ⟨hp,he⟩ := mem_filter.mp h
  have hv : q.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
    (by rw [Nat.support_factorization]; exact hp)
  exact ⟨(Nat.mem_primeFactors.mp hp).1,(Nat.mem_primeFactors.mp hp).2.1,by omega,by omega⟩

theorem divide (hq : 0 < q) (B : ℝ) :
    q ∣ firstModulus (star q) B * secondModulus q B := by
  have hs : initial q B ∣ ∏ p ∈ smallPrimes B, p^2 := by
    apply dvd_trans (b:=∏ p ∈ small q B, p^2)
    · exact prod_dvd_prod_of_dvd _ _ fun p hp =>
        pow_dvd_pow p (light_data (mem_filter.mp hp).1).2.2.2
    apply prod_dvd_prod_of_subset
    intro p hp
    exact mem_smallPrimes.mpr ⟨(light_data (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have hl : component q (large q B) ∣ secondModulus q B :=
    prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (light_data (mem_filter.mp hp).1).2.2.2
  have hd := mul_dvd_mul (dvd_refl (star q)) (mul_dvd_mul hs hl)
  rw [split_rest,split hq,← mul_assoc] at hd
  exact hd

theorem large_prime (hp : p ∈ large q B) :
    p.Prime ∧ p ∣ q ∧ B < (p:ℝ) ∧ ¬ p ∣ star q := by
  obtain ⟨hm,hb⟩ := mem_filter.mp hp
  obtain ⟨hp,hd,_,_⟩ := light_data hm
  refine ⟨hp,hd,lt_of_not_ge hb,?_⟩
  intro h
  have h' := (component_dvd_prime (show heavy q ⊆ q.primeFactors from filter_subset _ _) hp).mp h
  exact (mem_filter.mp hm).2 (mem_filter.mp h').2

theorem first_coprime_large (hp : p ∈ large q B) : ¬ p ∣ firstModulus (star q) B := by
  obtain ⟨hp',_,hb,hn⟩ := large_prime hp
  intro h
  obtain ⟨a,ha,hpa⟩ := (hp'.prime.dvd_finsetProd_iff _).mp ((hp'.dvd_mul.mp h).resolve_left hn)
  obtain ⟨ha',haB⟩ := mem_smallPrimes.mp ha
  have he := ((Nat.dvd_prime ha').mp (hp'.dvd_of_dvd_pow hpa)).resolve_left hp'.ne_one
  exact hb.not_ge (he ▸ haB)

theorem coprime_moduli (q : ℕ) (B : ℝ) :
    (firstModulus (star q) B).Coprime (secondModulus q B) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  obtain ⟨a,ha,hpa⟩ := (hp.prime.dvd_finsetProd_iff _).mp h2
  have he := ((Nat.dvd_prime (large_prime ha).1).mp (hp.dvd_of_dvd_pow hpa)).resolve_left hp.ne_one
  exact first_coprime_large ha (he ▸ h1)

end GroupIntersective.Sparse
