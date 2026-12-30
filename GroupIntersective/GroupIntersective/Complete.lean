import GroupIntersective.Gamma

/-! Section 7. The least complete multiple q♯ and its comparison with q. -/
noncomputable section
open Polynomial Finset
namespace GroupIntersective

def smallPrimes (U : ℝ) : Finset ℕ :=
  (range (⌊U⌋₊+1)).filter Nat.Prime

@[simp] theorem mem_smallPrimes {p : ℕ} {U : ℝ} :
    p ∈ smallPrimes U ↔ p.Prime ∧ (p:ℝ) ≤ U := by
  simp only [smallPrimes,mem_filter,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨ha,hp⟩
    exact ⟨hp,(Nat.le_floor_iff' hp.ne_zero).mp ha⟩
  · exact fun ⟨hp,ha⟩ => ⟨(Nat.le_floor_iff' hp.ne_zero).mpr ha,hp⟩

def Complete (f : ℤ[X]) (U : ℝ) (q : ℕ) : Prop :=
  ∀ p ∈ smallPrimes U, p ∣ q → p^gamma f p ∣ q

def deficient (f : ℤ[X]) (U : ℝ) (q : ℕ) : Finset ℕ :=
  (smallPrimes U).filter (fun p => 0 < q.factorization p ∧ q.factorization p < gamma f p)

def correction (f : ℤ[X]) (U : ℝ) (q : ℕ) : ℕ :=
  ∏ p ∈ deficient f U q, p ^ (gamma f p - q.factorization p)

def sharp (f : ℤ[X]) (U : ℝ) (q : ℕ) : ℕ := q * correction f U q

variable {f : ℤ[X]} {U : ℝ} {q : ℕ}

theorem prime_of_deficient {p : ℕ} (hp : p ∈ deficient f U q) : p.Prime :=
  (mem_smallPrimes.mp (mem_filter.mp hp).1).1

theorem correction_pos (f : ℤ[X]) (U : ℝ) (q : ℕ) : 0 < correction f U q :=
  prod_pos fun _ hp => pow_pos (prime_of_deficient hp).pos _

theorem sharp_pos (hq : 0 < q) : 0 < sharp f U q := Nat.mul_pos hq (correction_pos f U q)

theorem dvd_sharp (f : ℤ[X]) (U : ℝ) (q : ℕ) : q ∣ sharp f U q :=
  dvd_mul_right _ _

theorem prime_dvd_sharp {p : ℕ} (hp : p.Prime) : p ∣ sharp f U q ↔ p ∣ q := by
  refine ⟨fun hx => ?_,fun hx => hx.trans (dvd_sharp f U q)⟩
  rcases hp.dvd_mul.mp hx with hd | hd
  · exact hd
  unfold correction at hd
  obtain ⟨r,hr,hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have he := (Nat.dvd_prime (prime_of_deficient hr)).mp (hp.dvd_of_dvd_pow hpr)
  rw [he.resolve_left hp.ne_one]
  exact Nat.dvd_of_factorization_pos (mem_filter.mp hr).2.1.ne'

theorem sharp_complete (hq : 0 < q) : Complete f U (sharp f U q) := by
  intro p hp hdiv
  have hpr := (mem_smallPrimes.mp hp).1
  have hd := (prime_dvd_sharp hpr).mp hdiv
  rcases le_or_gt (gamma f p) (q.factorization p) with hle | hgt
  · exact ((hpr.pow_dvd_iff_le_factorization hq.ne').mpr hle).trans (dvd_sharp _ _ _)
  have hpos : 0 < q.factorization p := by
    apply (hpr.pow_dvd_iff_le_factorization hq.ne').mp
    rwa [pow_one]
  have hm : p ∈ deficient f U q := mem_filter.mpr ⟨hp,hpos,hgt⟩
  have hv := (hpr.pow_dvd_iff_le_factorization hq.ne').mpr (le_refl (q.factorization p))
  have hw : p^(gamma f p - q.factorization p) ∣ correction f U q :=
    dvd_prod_of_mem (fun r => r^(gamma f r - q.factorization r)) hm
  have ht := mul_dvd_mul hv hw
  rwa [← pow_add,Nat.add_sub_of_le hgt.le] at ht

theorem sharp_minimal {v : ℕ} (hv : Complete f U v) (hd : q ∣ v) :
    sharp f U q ∣ v := by
  by_cases hz : v = 0
  · rw [hz]
    exact dvd_zero _
  obtain ⟨w,rfl⟩ := hd
  have hq := left_ne_zero_of_mul hz
  have hw := right_ne_zero_of_mul hz
  apply mul_dvd_mul_left
  apply prod_prime_pow_dvd (fun _ hp => prime_of_deficient hp)
  intro p hp
  have hpr := prime_of_deficient hp
  have hdiv := Nat.dvd_of_factorization_pos (mem_filter.mp hp).2.1.ne'
  have hpow := hv p (mem_filter.mp hp).1 (dvd_mul_of_dvd_left hdiv w)
  rw [hpr.pow_dvd_iff_le_factorization hz,Nat.factorization_mul hq hw,Finsupp.add_apply] at hpow
  rw [hpr.pow_dvd_iff_le_factorization hw]
  omega

theorem lemma_7_1 {h : ℤ[X]} (hi : IsIntersective h) (hd : 2 ≤ h.natDegree) :
    ∃ B : ℕ, 0 < B ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ U : ℝ, ∀ q : ℕ, 0 < q →
      q ≤ sharp (auxiliary hi ℓ) U q ∧ sharp (auxiliary hi ℓ) U q ≤ q * B := by
  obtain ⟨B,hB,hp⟩ := equation_7_1 hi hd
  refine ⟨B,hB,?_⟩
  intro ℓ hℓ U q hq
  refine ⟨Nat.le_of_dvd (sharp_pos hq) (dvd_sharp _ _ _), Nat.mul_le_mul_left q ?_⟩
  apply le_trans _ (hp ℓ hℓ (deficient (auxiliary hi ℓ) U q) (fun _ hr => prime_of_deficient hr))
  apply prod_le_prod'
  intro p hr
  exact pow_le_pow_right₀ (prime_of_deficient hr).one_le
    (Nat.sub_le_sub_left (mem_filter.mp hr).2.1 _)

end GroupIntersective
