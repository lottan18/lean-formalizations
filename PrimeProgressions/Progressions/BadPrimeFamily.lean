import Progressions.BadPrimeMoment

/-! Treat all pairwise collisions in one estimate. A union of bad-prime
sets is contained in the set of prime divisors of the product. We use
this inclusion even when several pairs collide at the same prime. -/

open Finset Real PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BadPrime
open PrimeBounds

open MvPolynomial
variable {ι : Type*} {n k J D C H w : ℕ} {Z b : ℝ} {U : Finset ι}
  {M : Fin n → ℕ} {Q : ι → MvPolynomial (Fin n) ℤ}

def window (w : ℕ) (Z : ℝ) := (smallPrimes Z).filter fun p => w < p

@[simp] theorem mem_window {p : ℕ} :
    p ∈ window w Z ↔ p.Prime ∧ w < p ∧ (p:ℝ) ≤ Z := by
  simp only [window,mem_filter,mem_smallPrimes]; tauto

/-- The inputs needed from the system of polynomial differences. -/
structure Controlled (Q : ι → MvPolynomial (Fin n) ℤ) (U : Finset ι)
    (w J D C : ℕ) : Prop where
  count : U.card ≤ J
  degree : ∀ i ∈ U, (Q i).totalDegree ≤ D
  coeffs : ∀ i ∈ U, ∃ r, coeff r (Q i) ≠ 0 ∧ (coeff r (Q i)).natAbs ≤ (primorial w)^C

theorem Controlled.total (h : Controlled Q U w J D C) :
    (∏ i ∈ U, Q i).totalDegree ≤ J*D := by
  apply (totalDegree_finsetProd _ _).trans
  apply (sum_le_sum h.degree).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right D h.count

theorem natAbs_prod (U : Finset ι) (c : ι → ℤ) :
    (∏ i ∈ U, c i).natAbs = ∏ i ∈ U, (c i).natAbs := by
  induction U using Finset.cons_induction with
  | empty => simp
  | cons a U ha ih => rw [prod_cons,prod_cons,Int.natAbs_mul,ih]

/-- Use the product of one selected coefficient from each difference.
No information on the coefficient height of the expanded product is needed. -/
theorem Controlled.witness (h : Controlled Q U w J D C) :
    ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ (primorial w)^(C*J) ∧
    ∀ p : ℕ, p.Prime → ¬ (p:ℤ) ∣ c → reduction p (∏ i ∈ U, Q i) ≠ 0 := by
  classical
  choose! r hr hb using h.coeffs
  let f := fun i => coeff (r i) (Q i)
  refine ⟨∏ i ∈ U, f i,prod_ne_zero_iff.mpr hr,?_,?_⟩
  · rw [natAbs_prod,pow_mul]
    apply le_trans (b := ∏ _i ∈ U, (primorial w)^C)
    · exact prod_le_prod (fun _ _ => Nat.zero_le _) hb
    rw [prod_const]
    exact Nat.pow_le_pow_right (pow_pos (primorial_pos _) _) h.count
  · intro p hp hdiv
    let : Fact p.Prime := ⟨hp⟩
    rw [reduction,map_prod]
    apply prod_ne_zero_iff.mpr
    intro i hi
    exact reduction_ne (r := r i) (fun hd => hdiv (hd.trans (dvd_prod_of_mem f hi)))

/-- Pointwise support of the bad primes, allowing an arbitrary subfamily
of the collisions at each sample. -/
def Supported (Q : ι → MvPolynomial (Fin n) ℤ) (U : Finset ι) (a : Fin n → ℤ)
    (w : ℕ) (Z : ℝ) (E : Values M → Finset ℕ) : Prop :=
  ∀ x, ∀ p ∈ E x, p ∈ window w Z ∧ ∃ i ∈ U, (p:ℤ) ∣ eval (point a x) (Q i)

theorem Supported.subset {a : Fin n → ℤ} {E : Values M → Finset ℕ}
    (h : Supported Q U a w Z E) (x : Values M) :
    E x ⊆ dividing (window w Z) (eval (point a x) (∏ i ∈ U, Q i)) := by
  intro p hp
  obtain ⟨hw,i,hi,hd⟩ := h x p hp
  rw [eval_prod]
  exact mem_filter.mpr ⟨hw,hd.trans (dvd_prod_of_mem _ hi)⟩

/-- The exponential parameter may be any real bounded by the positive
integer `k`. A single estimate applies to every translated rectangle. -/
theorem family_moment (hk : 0 < k) (hb : b ≤ k) (hw : 1 < w) (hz : 2 ≤ Z)
    (hH : 0 < H) (hM : ∀ j, H ≤ M j) {a : Fin n → ℤ} {E : Values M → Finset ℕ}
    (h : Controlled Q U w J D C) (he : Supported Q U a w Z E) :
    average (fun x => exp (b * mass (E x)) - 1) ≤
      estimate n (J*D) k (C*J) w ((log Z)^k / H) := by
  obtain ⟨c,hc,hc',ht⟩ := h.witness
  apply le_trans _ (moment hk hw hz (fun _ hp => mem_window.mp hp)
    hH hM a _ h.total hc hc' (fun p hp => ht p (mem_window.mp hp).1))
  apply average_mono
  intro x
  apply le_trans _ (loss_mono k (he.subset x))
  exact sub_le_sub_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hb (mass_nonneg _))) _

/-- The common W-trick multiplier does not introduce extra primes above
the cutoff. The same residue cancels when subtracting two forms. -/
theorem remove_W {p : ℕ} (hp : p ∈ window w Z) (b x y : ℤ) :
    ((p:ℤ) ∣ ((primorial w:ℤ)*x + b) - ((primorial w:ℤ)*y + b)) ↔ (p:ℤ) ∣ x-y := by
  obtain ⟨hpr,hwp,_⟩ := mem_window.mp hp
  rw [add_sub_add_right_eq_sub,← mul_sub, (Nat.prime_iff_prime_int.mp hpr).dvd_mul]
  simp only [Int.natCast_dvd_natCast,hpr.dvd_primorial_iff,not_le.mpr hwp,false_or]

end Progressions.BadPrime

