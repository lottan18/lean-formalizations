import Squares
import Lean.Util.CollectAxioms
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin

/-!
# The divisor-completion argument in §6 of the squares manuscript

The archived proofs and their checksums remain in squares_lean/. This proof
uses the first ω(q) primes in the completion tail and carries this estimate
through to the upper bound and its difference-free corollary.
-/

noncomputable section
namespace SquarePaper.Manuscript
open Filter Finset Squares
open scoped Topology

/-- The manuscript indexes the first prime by 1. -/
def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n-1)

def primesThrough (P : ℕ) : Finset ℕ := (range (P+1)).filter Nat.Prime

theorem nthPrime_prime (n : ℕ) : (nthPrime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

theorem primesThrough_card {n : ℕ} (hn : 0 < n) :
    (primesThrough (nthPrime n)).card = n := by
  rw [primesThrough, ← Nat.count_eq_card_filter_range, nthPrime,
    Nat.count_nth_succ_of_infinite Nat.infinite_setOf_prime]
  omega

/-- Chebyshev's lower estimate at the prime cutoff, deduced from the
ordinary prime number theorem (modulus 1) already in the project. -/
theorem eventually_half_theta :
    ∀ᶠ x : ℝ in atTop, x / 2 ≤ Erdos279.progressionTheta 1 0 x := by
  have hpnt := Erdos279.progressionTheta_isEquivalent (by decide : 0 < 1)
    (by decide : Nat.Coprime 0 1)
  obtain ⟨f, hf, heq⟩ := hpnt.exists_eq_mul
  have hhalf : ∀ᶠ y in atTop, (1/2:ℝ) ≤ f y :=
    hf.eventually (eventually_ge_nhds (by norm_num : (1/2:ℝ) < 1))
  filter_upwards [heq, hhalf, eventually_ge_atTop (0:ℝ)] with x he h hx
  simp only [Pi.mul_apply, Nat.totient_one, Nat.cast_one, div_one] at he
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_right h hx]

private theorem theta_upper (P : ℕ) :
    Erdos279.progressionTheta 1 0 P ≤ (primesThrough P).card * Real.log P := by
  have he : Erdos279.progressionTheta 1 0 P =
      ∑ p ∈ primesThrough P, Real.log p := by
    have hset : Iic P = range (P+1) := by ext x; simp; omega
    simp [Erdos279.progressionTheta, primesThrough, sum_filter, hset, Nat.mod_one]
  rw [he]
  apply (sum_le_sum (g := fun _ ↦ Real.log P) ?_).trans_eq
  · rw [sum_const, nsmul_eq_mul]
  · intro p hp
    obtain ⟨hl,hp⟩ := mem_filter.mp hp
    exact Real.log_le_log (by exact_mod_cast hp.pos)
      (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hl))

private theorem log_le_half (t : ℝ) (ht : 0 < t) : Real.log t ≤ t/2 := by
  have h := Real.log_le_sub_one_of_pos (half_pos ht)
  rw [Real.log_div ht.ne' (by norm_num)] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- The estimate pₙ ≪ n log(3n), uniformly down to the first prime. -/
theorem nthPrime_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (nthPrime n : ℝ) ≤ C * ((n:ℝ) * Real.log (3*n)) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp eventually_half_theta
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨max 4 (X / Real.log 3), by positivity, ?_⟩
  intro n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hlogn : Real.log 3 ≤ Real.log (3*n) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogn' := hlogn.trans (le_mul_of_one_le_left (hlog.trans_le hlogn).le hn')
  by_cases hx : X ≤ (nthPrime n : ℝ)
  · have ht := (hX _ hx).trans (theta_upper _)
    rw [primesThrough_card hn] at ht
    have hp : (1:ℝ) < nthPrime n := by exact_mod_cast (nthPrime_prime n).one_lt
    have hl := Real.log_pos hp
    have hle : (nthPrime n:ℝ) ≤ (2*n) * Real.log (nthPrime n) := by linarith
    have h := Real.log_le_log (by linarith : (0:ℝ) < nthPrime n) hle
    rw [Real.log_mul (by positivity) hl.ne'] at h
    have hcomp : Real.log (2*n) ≤ Real.log (3*n) :=
      Real.log_le_log (by positivity) (by linarith)
    have h' : Real.log (nthPrime n) ≤ 2 * Real.log (3*n) := by
      linarith [log_le_half _ hl]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (hlog.trans_le hlogn').le)
    nlinarith only [hle, mul_le_mul_of_nonneg_left h' hn₀.le]
  · have hx' : 0 < X := (by exact_mod_cast (nthPrime_prime n).pos :
        (0:ℝ) < nthPrime n).trans (lt_of_not_ge hx)
    apply (lt_of_not_ge hx).le.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (hlog.trans_le hlogn').le)
    simpa [hlog.ne'] using mul_le_mul_of_nonneg_left hlogn' (div_pos hx' hlog).le

private theorem log_two_lb : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

private theorem log_three_lb : (2:ℝ)/3 ≤ Real.log 3 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3⁻¹)
  rw [Real.log_inv] at h
  linarith

private theorem log_three_q_lb {q : ℕ} (hq : 1 < q) :
    (7:ℝ)/6 ≤ Real.log (3*q) := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hq', log_two_lb, log_three_lb]

/-- The manuscript's bound ω(q) ≪ log(3q)/log log(3q). Either ω(q)² is
small, or the largest half of the distinct prime factors pay at least
one fourth of log log(3q) each in the sum of their logarithms. -/
theorem omega_bound {q : ℕ} (hq : 1 < q) :
    (q.primeFactors.card:ℝ) ≤ 16 * Real.log (3*q) / Real.log (Real.log (3*q)) := by
  let L := Real.log (3*q)
  have hL : (7:ℝ)/6 ≤ L := log_three_q_lb hq
  have hL₀ : 0 < L := by linarith
  have hll : 0 < Real.log L := Real.log_pos (by linarith)
  have hq₀ : 0 < q := by omega
  have hq' : (0:ℝ) < q := by exact_mod_cast hq₀
  have hqL : Real.log q ≤ L := Real.log_le_log hq' (by linarith)
  apply (le_div_iff₀ hll).mpr
  let n := q.primeFactors.card
  change (n:ℝ) * Real.log L ≤ 16 * L
  by_cases hsmall : (n:ℝ) ≤ Real.sqrt L
  · have hli : Real.log L ≤ Real.sqrt L := by
      have h := log_le_half _ (Real.sqrt_pos.mpr hL₀)
      rw [Real.log_sqrt hL₀.le] at h
      linarith
    calc
      _ ≤ Real.sqrt L * Real.sqrt L :=
        mul_le_mul hsmall hli hll.le (Real.sqrt_nonneg _)
      _ ≤ _ := by rw [Real.mul_self_sqrt hL₀.le]; linarith
  have hbig : L ≤ (n:ℝ)^2 := by
    rw [← Real.sq_sqrt hL₀.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (lt_of_not_ge hsmall).le _
  let s := q.primeFactors.filter (fun p ↦ n ≤ 2*p)
  have hs : n ≤ 2 * s.card := by
    have hsub : q.primeFactors.filter (fun p ↦ ¬n ≤ 2*p) ⊆ Icc 1 (n/2) := by
      intro p hp
      obtain ⟨hm,hp⟩ := mem_filter.mp hp
      have := (Nat.prime_of_mem_primeFactors hm).pos
      exact mem_Icc.mpr ⟨this, by omega⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hsplit : s.card + (q.primeFactors.filter (fun p ↦ ¬n ≤ 2*p)).card = n :=
      filter_card_add_filter_neg_card_eq_card _
    omega
  have hsum := PrimeEstimates.sum_log_prime_divisors_le s hq₀
    (fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    (fun p hp ↦ (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1)
  have hpoint (p : ℕ) (hp : p ∈ s) : Real.log L ≤ 4 * Real.log p := by
    obtain ⟨hp, hnp⟩ := mem_filter.mp hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hnp' : (n:ℝ) ≤ (p:ℝ)^2 := by
      have hnp'' : (n:ℝ) ≤ 2*p := by exact_mod_cast hnp
      nlinarith
    have hpow : L ≤ (p:ℝ)^4 :=
      hbig.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hnp' 2).trans_eq (by ring))
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hL₀ hpow
  have hc := sum_le_sum hpoint
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hc
  have hs' : (n:ℝ) ≤ 2*s.card := by exact_mod_cast hs
  linarith [mul_le_mul_of_nonneg_right hs' hll.le]

/-- Combining the quoted ω(q) estimate with log(3ω(q)) ≪ log log(3q). -/
theorem omega_log_bound {q : ℕ} (hq : 1 < q) (hn : 0 < q.primeFactors.card) :
    (q.primeFactors.card:ℝ) * Real.log (3 * q.primeFactors.card) ≤ 624 * Real.log q := by
  let n := q.primeFactors.card
  let L := Real.log (3*q)
  have hL : (7:ℝ)/6 ≤ L := log_three_q_lb hq
  have hll : 0 < Real.log L := Real.log_pos (by linarith)
  have hq₀ : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hqL : Real.log q ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hLq : L ≤ 3 * Real.log q := by
    have h3 : Real.log 3 ≤ 2 * Real.log q := by
      have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by nlinarith : (3:ℝ) ≤ (q:ℝ)^2)
      simpa only [Real.log_pow, Nat.cast_ofNat] using h
    dsimp [L]
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  have hsum := PrimeEstimates.sum_log_prime_divisors_le q.primeFactors (by omega : 0 < q)
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) (fun _ hp ↦ (Nat.mem_primeFactors.mp hp).2.1)
  have hnL : (n:ℝ) ≤ 2 * L := by
    have h := sum_le_sum (s := q.primeFactors) (fun p hp ↦
      log_two_lb.trans (Real.log_le_log (by norm_num)
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le : (2:ℝ) ≤ p)))
    rw [sum_const, nsmul_eq_mul] at h
    dsimp [n]
    linarith
  have h3n : (3:ℝ) * n ≤ L^13 := by
    have hpow : (6:ℝ) ≤ L^12 :=
      le_trans (by norm_num : (6:ℝ) ≤ (7/6:ℝ)^12) (pow_le_pow_left₀ (by norm_num) hL _)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ L)]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log (3 * n) ≤ 13 * Real.log L := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity : (0:ℝ) < 3*n) h3n
  have ho : (n:ℝ) * Real.log L ≤ 16 * L := (le_div_iff₀ hll).mp (omega_bound hq)
  change (n:ℝ) * Real.log (3*n) ≤ _
  linarith [mul_le_mul_of_nonneg_left hlog hn'.le]

/-- The sum over the prime divisors is maximized by the first ω primes. -/
theorem compare_first_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hn : 0 < s.card) :
    (∑ p ∈ s, 2 / (Real.sqrt p - 1)) ≤
      ∑ p ∈ primesThrough (nthPrime s.card), 2 / (Real.sqrt p - 1) := by
  let P := nthPrime s.card
  let t := primesThrough P
  let w (p : ℕ) := 2 / (Real.sqrt p - 1)
  have hpos {p : ℕ} (hp : p.Prime) : 0 < Real.sqrt p - 1 := by
    have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    exact sub_pos.mpr (by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hp')
  have hw {p r : ℕ} (hp : p.Prime) (hpr : p ≤ r) : w r ≤ w p :=
    div_le_div_of_nonneg_left (by norm_num) (hpos hp)
      (sub_le_sub_right (Real.sqrt_le_sqrt (by exact_mod_cast hpr)) _)
  have hlo (p : ℕ) (hp : p ∈ s \ t) : w p ≤ w P := by
    apply hw (nthPrime_prime _)
    by_contra! h
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_range.mpr (by omega),
      hs p (mem_sdiff.mp hp).1⟩)
  have hhi (p : ℕ) (hp : p ∈ t \ s) : w P ≤ w p := by
    obtain ⟨hl,hp⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    exact hw hp (Nat.le_of_lt_succ (mem_range.mp hl))
  have he : (s \ t).card = (t \ s).card :=
    card_sdiff_comm (primesThrough_card hn).symm
  have hcmp : (∑ p ∈ s \ t, w p) ≤ ∑ p ∈ t \ s, w p := by
    apply (sum_le_sum hlo).trans
    apply le_trans _ (sum_le_sum hhi)
    rw [sum_const, sum_const, he]
  have hdiff := sum_sdiff_sub_sum_sdiff (s₁ := s) (s₂ := t) (f := w)
  change (∑ p ∈ s, w p) ≤ ∑ p ∈ t, w p
  linarith

theorem sum_through_prime_le (P : ℕ) :
    (∑ p ∈ primesThrough P, 2 / (Real.sqrt p - 1)) ≤ 16 * Real.sqrt P := by
  have hsum : (∑ i ∈ range (P+1), 1 / Real.sqrt i) ≤ 2 * Real.sqrt P := by
    rw [sum_range_succ']
    simpa only [Nat.cast_zero, Real.sqrt_zero, div_zero, add_zero, Nat.cast_add, Nat.cast_one]
      using PrimeEstimates.sum_inv_sqrt_succ_le P
  calc
    _ ≤ ∑ p ∈ primesThrough P, 8 * (1 / Real.sqrt p) := by
      exact sum_le_sum fun p hp ↦ by
        simpa only [mul_one_div] using TailProduct.local_tail_le (mem_filter.mp hp).2
    _ ≤ ∑ p ∈ range (P+1), 8 * (1 / Real.sqrt p) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ ≤ _ := by rw [← mul_sum]; linarith

/-- The subexponential factor in the proof of the divisor-completion lemma. -/
theorem prime_product_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ q : ℕ, 0 < q →
      (∏ p ∈ q.primeFactors, (1 + 2 / (Real.sqrt p - 1))) ≤
        Real.exp (A * Real.sqrt (Real.log q)) := by
  obtain ⟨C,hC,hprime⟩ := nthPrime_bound
  refine ⟨16 * Real.sqrt (624*C), by positivity, ?_⟩
  intro q hq
  apply (CompleteSum.product_one_add_le_exp_sum q.primeFactors
    (fun p ↦ 2 / (Real.sqrt p - 1)) (fun p hp ↦ by
      have h : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
      exact div_nonneg (by norm_num) (sub_nonneg.mpr h.le))).trans
  apply Real.exp_le_exp.mpr
  by_cases hn : 0 < q.primeFactors.card
  · apply (compare_first_primes (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hn).trans
    apply (sum_through_prime_le _).trans
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    have hq' : 1 < q := by
      by_contra! h
      have : q = 1 := by omega
      simp [this] at hn
    exact (hprime _ hn).trans ((mul_le_mul_of_nonneg_left (omega_log_bound hq' hn) hC.le).trans_eq
      (by ring))
  · rw [card_eq_zero.mp (by omega : q.primeFactors.card = 0), sum_empty]
    positivity

/-- Replacing p ∣ D by p ∣ q and completing the Euler product. -/
theorem divisor_tail_factor :
    ∃ A : ℝ, 0 < A ∧ ∀ q : ℕ, 0 < q →
      (∑ h ∈ (DivisorRoot.D q).divisors, (1 / Real.sqrt h) *
        ∑ e ∈ h.divisors, |(ArithmeticFunction.moebius e : ℝ)|) ≤
      Real.exp (A * Real.sqrt (Real.log q)) := by
  obtain ⟨A,hA,hprod⟩ := prime_product_bound
  refine ⟨A,hA,fun q hq ↦ ?_⟩
  apply (TailProduct.tail_sum_le_product (DivisorRoot.D_ne_zero hq.ne')).trans
  apply le_trans _ (hprod q hq)
  have hl (p : ℕ) (hp : p ∈ q.primeFactors) : 1 ≤ 1 + 2 / (Real.sqrt p - 1) := by
    have h : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) (sub_nonneg.mpr h.le))
  have hsub : (DivisorRoot.D q).primeFactors ⊆ q.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.mem_primeFactors.mp hp).2.1.trans (DivisorRoot.D_dvd _), hq.ne'⟩
  rw [← prod_sdiff hsub]
  exact le_mul_of_one_le_left
    (prod_nonneg (fun p hp ↦ zero_le_one.trans (hl p (hsub hp))))
    (by
      simpa only [prod_const_one] using (prod_le_prod
        (s := q.primeFactors \ (DivisorRoot.D q).primeFactors)
        (f := fun _ ↦ (1:ℝ)) (fun _ _ ↦ zero_le_one)
        (fun p hp ↦ hl p (mem_sdiff.mp hp).1)))

open Squares.UpperParameters Squares.ArithmeticApproximation

/-- The elementary completion-tail factor is eventually absorbed into
`H^(-c/(64Y))`. -/
theorem eventually_absorb_by_prime_count (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop, Real.log (2 * Real.sqrt 2) +
      A * Real.sqrt (Real.log H) ≤
      (7*c / (64 * parameterY H)) * Real.log H := by
  have hcoef := (Filter.Tendsto.const_mul_atTop (div_pos (mul_pos (by norm_num : (0:ℝ) < 7) hc) (by norm_num : (0 : ℝ) < 64))
    (tendsto_sqrt.comp tendsto_loglog)).eventually
      (eventually_ge_atTop (|Real.log (2 * Real.sqrt 2)| + A))
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_loglog.eventually_gt_atTop 0, hcoef] with H hH hA1 hL hcoef
  have hs1 : 1 ≤ Real.sqrt (Real.log H) := by
    simpa using Real.sqrt_le_sqrt hA1
  have hlog : Real.log (2 * Real.sqrt 2) ≤
      |Real.log (2 * Real.sqrt 2)| * Real.sqrt (Real.log H) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hs1)
  calc
    _ ≤ (|Real.log (2 * Real.sqrt 2)| + A) * Real.sqrt (Real.log H) := by
      nlinarith only [hlog]
    _ ≤ ((7*c / 64) * Real.sqrt (Real.log (Real.log H))) * Real.sqrt (Real.log H) :=
      mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
    _ = _ := by
      rw [show 7*c / (64 * parameterY H) * Real.log H =
        (7*c / 64) * (Real.log H / parameterY H) by ring, log_div_parameterY hH hL]
      ring

/-- §6, the divisor-completion lemma with c = c₀/64. -/
theorem eventually_divisor_completion {c : ℝ} (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop, ∀ (q a : ℕ) [NeZero q], a.Coprime q → (q : ℝ) ≤ H →
      ‖completeAverage q a ⌊H ^ (1 / 8 : ℝ)⌋₊ (ArithmeticWeights.averagedWeight c (parameterY H)) -
        completedAverage q a (ArithmeticWeights.averagedWeight c (parameterY H))‖ ≤
      H ^ (-c / (64 * parameterY H)) := by
  obtain ⟨A,hA,hfactor⟩ := divisor_tail_factor
  filter_upwards [eventually_gt_atTop (1:ℝ), tendsto_parameterY.eventually_gt_atTop 1,
    eventually_rate hc, eventually_balance, eventually_absorb_by_prime_count A hc]
    with H hH hY hrate hbalance habsorb
  intro q a hq ha hqH
  let Y := parameterY H
  have hδ : 0 ≤ 2 * H ^ (-c / (8 * Y)) := by positivity
  have ht := completeAverage_completion_error_divisor q a ⌊H ^ (1 / 8 : ℝ)⌋₊ ha
    (ArithmeticWeights.averagedWeight c Y) hδ
    (by
      intro d hd
      have hd0 : d ≠ 0 := by omega
      rw [abs_of_nonneg (ArithmeticWeights.averagedWeight_bounds hc hY hd0).1.le]
      exact ArithmeticWeights.averagedWeight_tail hc hY hH hrate hbalance (Nat.lt_of_floor_lt hd))
  have hsum := hfactor q (NeZero.pos q)
  have hq₀ : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hinc : Real.exp (A * Real.sqrt (Real.log q)) ≤ Real.exp (A * Real.sqrt (Real.log H)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Real.log_le_log hq₀ hqH)) hA.le)
  have hH₀ : 0 < H := zero_lt_one.trans hH
  have htwo : 0 < 2 * Real.sqrt 2 := by positivity
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left (hsum.trans hinc)
    (mul_nonneg hδ (Real.sqrt_nonneg 2))).trans
  change _ ≤ H ^ (-c / (64*Y))
  rw [Real.rpow_def_of_pos hH₀, Real.rpow_def_of_pos hH₀]
  calc
    _ = Real.exp (Real.log (2 * Real.sqrt 2) + Real.log H * (-c / (8*Y)) +
        A * Real.sqrt (Real.log H)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log htwo]
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      change Real.log (2 * Real.sqrt 2) + A * Real.sqrt (Real.log H) ≤
        (7*c / (64 * Y)) * Real.log H at habsorb
      ring_nf at habsorb ⊢
      linarith only [habsorb]

/-- The completed average lies in the required quarter sector, while its
truncation has a uniformly small absolute error, for every denominator `q ≤ H`. -/
theorem eventually_major_arc_by_prime_count {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 2)
    (hcsmall : 3 * PrimeEstimates.primeConstant * c ≤ 1)
    (hcsector : 6 * Real.sqrt 2 * PrimeEstimates.primeConstant * c ≤ 1 / 2) :
    ∀ᶠ H : ℝ in atTop, ∀ (q a : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩;
      (q : ℝ) ≤ H → a.Coprime q →
        InQuarterSector (ArithmeticApproximation.completedAverage q a
          (ArithmeticWeights.averagedWeight c (parameterY H))) ∧
        ‖ArithmeticApproximation.completeAverage q a ⌊H ^ (1 / 8 : ℝ)⌋₊
            (ArithmeticWeights.averagedWeight c (parameterY H)) -
          ArithmeticApproximation.completedAverage q a
            (ArithmeticWeights.averagedWeight c (parameterY H))‖ ≤
          Real.exp (-(c / 64) * Real.sqrt (Real.log H * Real.log (Real.log H))) := by
  filter_upwards [eventually_gt_atTop (1:ℝ), tendsto_parameterY.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_parameterY).eventually_ge_atTop 2,
    tendsto_parameterY.eventually_ge_atTop (2 * PrimeEstimates.primeConstant),
    eventually_divisor_completion hc, tendsto_loglog.eventually_gt_atTop 0]
    with H hH hY hlog hlarge hcompletion hL
  intro q a hq hqH ha
  letI : NeZero q := ⟨hq.ne'⟩
  have hY1 : 1 < parameterY H := by linarith
  constructor
  · apply quarterSector_of_close
    have hm := ArithmeticApproximation.completedAverage_bound q a ha hc hc1 hY hlog hlarge hcsmall
    have hb := (ArithmeticWeights.averagedWeight_bounds hc hY1
      (DivisorRoot.D_ne_zero hq.ne')).1.le
    have hmul := mul_le_mul_of_nonneg_right hcsector hb
    exact hm.trans (by simpa only [one_div, inv_mul_eq_div] using hmul)
  · have ht := hcompletion q a ha hqH
    have heq : -c / (64 * parameterY H) = -(c / 64) / parameterY H := by ring
    rw [heq, parameter_power_eq_exp hH hL] at ht
    exact ht

open Squares.UpperConstruction Squares.UpperAsymptotic Squares.UpperError

/-- For each admissible fixed arithmetic parameter, the construction proves
the claimed asymptotic upper bound. -/
theorem upperBoundClaim_of_parameter_by_prime_count {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1/2)
    (hcsmall : 3*PrimeEstimates.primeConstant*c ≤ 1)
    (hcsector : 6*Real.sqrt 2*PrimeEstimates.primeConstant*c ≤ 1/2) : UpperBoundClaim := by
  let d := c/64
  have hd : 0 < d := div_pos hc (by norm_num)
  have hheight := height_tendsto.comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ N : ℕ in atTop, ∃ a₀ : ℝ, ∃ a : ℕ → ℝ,
      IsSquareWitness (Nat.sqrt N) a₀ a ∧ 0 ≤ a₀ ∧
        a₀ ≤ Real.exp (-(d/8)*decayScale N) := by
    filter_upwards [hheight.eventually_ge_atTop 2,
      hheight.eventually (tendsto_parameterY.eventually_gt_atTop 1),
      hheight.eventually (eventually_major_arc_by_prime_count hc hc1 hcsmall hcsector),
      analyticError_le_half_main_eventually,
      witness_error_le_eventually hd,
      exponential_rate_transfer hd (by norm_num : (0 : ℝ) < 3)]
      with N hH hY hmajor hsmall hanalytic htransfer
    let H := height N
    let V := dilationCutoff H
    let b := ArithmeticWeights.averagedWeight c (parameterY H)
    let δ := Real.exp (-d*scale H)
    have hV : 1 ≤ V := by
      apply (Nat.one_le_floor_iff _).2
      exact Real.one_le_rpow ((by norm_num : (1 : ℝ) ≤ 2).trans hH) (by norm_num)
    have hb1 : b 1 = 1 := ArithmeticWeights.averagedWeight_one hc hY
    have hb : ∀ n ∈ Finset.Icc 1 V, |b n| ≤ 1 := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hh := ArithmeticWeights.averagedWeight_bounds hc hY hn0
      exact (abs_of_pos hh.1).trans_le hh.2
    obtain ⟨a₀, a, hw, ha0, ha⟩ := finite_witness V N b hV hb1 hb hH
      (Real.exp_pos _).le hmajor hsmall
    refine ⟨a₀, a, hw, ha0, ha.trans ?_⟩
    calc
      (2/Real.sqrt Real.pi)*(analyticError V H N/H)+2*δ ≤ 3*Real.exp (-d*scale H) := by
        dsimp [V, H, δ]
        linarith [hanalytic]
      _ ≤ _ := htransfer
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hevent
  exact ⟨d/8, div_pos hd (by norm_num), N₀, hN₀⟩

/-- Theorem 1.1: there are nonnegative normalized square-frequency
polynomials whose constant term decays at the claimed stretched exponential rate. -/
theorem upperBoundClaim_by_prime_count : UpperBoundClaim := by
  obtain ⟨hc, hc1, hcsmall, hcsector⟩ := arithmeticConstant_bounds
  exact upperBoundClaim_of_parameter_by_prime_count hc hc1 hcsmall hcsector

/-- Corollary 1.2: the quantitative square-difference-free bound. -/
theorem sarkozyClaim_by_prime_count : SarkozyClaim := upperBoundClaim_implies_sarkozyClaim upperBoundClaim_by_prime_count

#print axioms nthPrime_bound
#print axioms omega_bound
#print axioms omega_log_bound
#print axioms compare_first_primes
#print axioms prime_product_bound
#print axioms divisor_tail_factor
#print axioms eventually_divisor_completion
#print axioms eventually_major_arc_by_prime_count
#print axioms upperBoundClaim_by_prime_count
#print axioms sarkozyClaim_by_prime_count

end SquarePaper.Manuscript

open Lean in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (name, info) in env.constants.toList do
    let origin := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!.toString
      | none => env.mainModule.toString
    if info.isTheorem && origin == env.mainModule.toString then
      names := names.push name
  if names.isEmpty then throwError "No manuscript theorems were found."
  -- Share the dependency traversal so that common mathlib dependencies are
  -- examined once, rather than once for every manuscript theorem.
  let collectAll : CollectAxioms.M Unit := do
    for name in names do
      CollectAxioms.collect name
  let (_, state) := (collectAll.run env).run {}
  let unexpected := state.axioms.filter fun n =>
    n != ``propext && n != ``Classical.choice && n != ``Quot.sound
  unless unexpected.isEmpty do
    throwError "Unexpected axioms in manuscript theorems: {unexpected}"
  logInfo m!"PASS: {names.size} manuscript theorems depend only on propext, Classical.choice, and Quot.sound."

