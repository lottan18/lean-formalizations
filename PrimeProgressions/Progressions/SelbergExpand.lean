import Progressions.SelbergCRT

/-!
# Truncation and expansion of a product of Selberg squares

The multiplier of nonsquarefree tuples vanishes. On squarefree tuples
the simultaneous divisibility conditions are exactly the local prime tests.
-/
open Finset Real PrimeLattice.IndependentBases PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Selberg

variable {α : Type} [Fintype α] {χ : ℝ → ℝ} {W b N : ℕ} {R : ℝ}
  {D : α → ℕ × ℕ}

theorem squarefree_dvd {d : ℕ} {n : ℤ} (hd : Squarefree d)
    (hn : ∀ p ∈ d.primeFactors, (p:ℤ) ∣ n) : (d:ℤ) ∣ n := by
  rw [Int.natCast_dvd]
  by_cases hz : n.natAbs = 0
  · rw [hz]; exact dvd_zero d
  have hs : d.primeFactors ⊆ n.natAbs.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
      Int.natCast_dvd.mp (hn p hp),hz⟩
  calc
    d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
    _ ∣ ∏ p ∈ n.natAbs.primeFactors, p := prod_dvd_prod_of_subset _ _ id hs
    _ ∣ n.natAbs := Nat.prod_primeFactors_dvd _

def SquarefreeTuple (D : α → ℕ × ℕ) : Prop :=
  ∀ i, Squarefree (D i).1 ∧ Squarefree (D i).2

theorem squarefree_of_multiplier (h : multiplier χ R D ≠ 0) : SquarefreeTuple D := by
  intro i
  have hi := prod_ne_zero_iff.mp h i (mem_univ _)
  constructor
  · by_contra hc
    exact hi (by simp [coeff,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hc])
  · by_contra hc
    exact hi (by simp [coeff,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hc])

theorem modulus_pos (hd : SquarefreeTuple D) : 0 < modulus D :=
  prod_pos fun i _ => mul_pos (Nat.pos_of_ne_zero (hd i).1.ne_zero)
    (Nat.pos_of_ne_zero (hd i).2.ne_zero)

def test (n : ℤ) (m : ℕ × ℕ) : ℝ := if (m.1:ℤ) ∣ n ∧ (m.2:ℤ) ∣ n then 1 else 0

def argument (W b : ℕ) (h : ℤ) (x : ℕ) : ℤ := W * (x + h) + b

def primeTest (W b : ℕ) (h : α → ℤ) (D : α → ℕ × ℕ) (p x : ℕ) : ℝ :=
  if ∀ i ∈ active D p, (p:ℤ) ∣ argument W b (h i) x then 1 else 0

theorem argument_mod (W b p x : ℕ) (a : ℤ) :
    (p:ℤ) ∣ argument W b a (x%p) ↔ (p:ℤ) ∣ argument W b a x := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,argument,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,ZMod.natCast_mod]

theorem tests_iff (hd : SquarefreeTuple D) (n : α → ℤ) :
    (∀ i, ((D i).1:ℤ) ∣ n i ∧ ((D i).2:ℤ) ∣ n i) ↔
    (∀ p ∈ (modulus D).primeFactors, ∀ i ∈ active D p, (p:ℤ) ∣ n i) := by
  constructor
  · intro h p _ i hi
    rcases (mem_filter.mp hi).2 with hs|hs
    · exact (Int.natCast_dvd_natCast.mpr hs).trans (h i).1
    · exact (Int.natCast_dvd_natCast.mpr hs).trans (h i).2
  intro h i
  have hp : (D i).1 * (D i).2 ∣ modulus D :=
    dvd_prod_of_mem (fun j => (D j).1 * (D j).2) (mem_univ i)
  constructor
  · apply squarefree_dvd (hd i).1
    intro p hm
    exact h p (Nat.primeFactors_mono ((dvd_mul_right _ _).trans hp) (modulus_pos hd).ne' hm)
      i (mem_filter.mpr ⟨mem_univ _,Or.inl (Nat.mem_primeFactors.mp hm).2.1⟩)
  · apply squarefree_dvd (hd i).2
    intro p hm
    exact h p (Nat.primeFactors_mono ((dvd_mul_left _ _).trans hp) (modulus_pos hd).ne' hm)
      i (mem_filter.mpr ⟨mem_univ _,Or.inr (Nat.mem_primeFactors.mp hm).2.1⟩)

theorem test_product (hd : SquarefreeTuple D) (W b : ℕ) (h : α → ℤ) (x : ℕ) :
    (∏ i, test (argument W b (h i) x) (D i)) =
      periodicProduct (modulus D).primeFactors (primeTest W b h D) x := by
  unfold periodicProduct primeTest test
  simp only [argument_mod]
  by_cases hc : ∀ i, ((D i).1:ℤ) ∣ argument W b (h i) x ∧
      ((D i).2:ℤ) ∣ argument W b (h i) x
  · rw [prod_ite_of_true (fun i _ => hc i),prod_ite_of_true ((tests_iff hd _).mp hc),
      prod_const_one,prod_const_one]
  · have hp := mt (tests_iff hd _).mpr hc
    push Not at hp hc
    obtain ⟨i,hi⟩ := hc
    obtain ⟨p,hp,hp'⟩ := hp
    rw [prod_eq_zero (mem_univ i) (if_neg (fun h => hi h.1 h.2))]
    symm
    exact prod_eq_zero hp (if_neg (by simpa using hp'))

theorem density_error [NeZero N] (hd : SquarefreeTuple D) (W b : ℕ) (h : α → ℤ) :
    |(average fun x : ZMod N => ∏ i, test (argument W b (h i) x.val) (D i)) -
        density W b h D| ≤ modulus D / (N:ℝ) := by
  simp_rw [test_product hd]
  apply le_trans (mean_error (N:=N) (P:=(modulus D).primeFactors)
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1) (primeTest W b h D)
    (fun _ _ _ => by unfold primeTest; split <;> simp))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (Nat.le_of_dvd (modulus_pos hd) (Nat.prod_primeFactors_dvd _))


theorem truncate (hχ : Cutoff χ) (hR : 1 < R) {n : ℤ} (hn : n ≠ 0) :
    mollified χ R n.natAbs =
      ∑ d ∈ Icc 1 ⌊R⌋₊, if (d:ℤ) ∣ n then coeff χ R d else 0 := by
  let S := n.natAbs.divisors.filter fun d : ℕ => (d:ℝ) ≤ R
  have he : S = (Icc 1 ⌊R⌋₊).filter (fun d : ℕ => (d:ℤ) ∣ n) := by
    ext d
    simp only [S,mem_filter,Nat.mem_divisors,mem_Icc,Int.natCast_dvd,
      Nat.le_floor_iff (zero_lt_one.trans hR).le]
    have hp := Int.natAbs_pos.mpr hn
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hp,h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,hp.ne'⟩,h.1.2⟩⟩
  rw [← sum_filter, ← he]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro d hd hds
  have hr : R < d := lt_of_not_ge fun h => hds (mem_filter.mpr ⟨hd,h⟩)
  rw [coeff,hχ.support _ ((lt_div_iff₀ (log_pos hR)).mpr
    (by rw [one_mul]; exact log_lt_log (zero_lt_one.trans hR) hr)),mul_zero]

theorem square (hχ : Cutoff χ) (hR : 1 < R) {n : ℤ} (hn : n ≠ 0) :
    mollified χ R n.natAbs ^ 2 =
      ∑ m ∈ Icc 1 ⌊R⌋₊ ×ˢ Icc 1 ⌊R⌋₊, (coeff χ R m.1 * coeff χ R m.2) * test n m := by
  rw [truncate hχ hR hn,sq,sum_mul_sum,sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : (i:ℤ) ∣ n <;> by_cases hj : (j:ℤ) ∣ n <;> simp [test,hi,hj]

theorem expand (hχ : Cutoff χ) (hR : 1 < R) (W : ℕ) (n : α → ℤ) (hn : ∀ i, n i ≠ 0) :
    (∏ i, localWeight χ W R (n i).natAbs) = scale W R ^ Fintype.card α *
      ∑ D ∈ tuples α R, multiplier χ R D * ∏ i, test (n i) (D i) := by
  classical
  simp only [localWeight,prod_mul_distrib,prod_const,card_univ]
  congr 1
  calc
    _ = ∏ i, ∑ m ∈ Icc 1 ⌊R⌋₊ ×ˢ Icc 1 ⌊R⌋₊,
          (coeff χ R m.1 * coeff χ R m.2) * test (n i) m :=
      prod_congr rfl fun i _ => square hχ hR (hn i)
    _ = _ := by
      rw [prod_univ_sum]
      simp only [prod_mul_distrib,multiplier,tuples]

theorem argument_ne (hw : 1 < W) (hb : Nat.Coprime W b) (a : ℤ) (x : ℕ) :
    argument W b a x ≠ 0 := by
  intro hz
  have hd : W ∣ b :=
    Int.natCast_dvd_natCast.mp ⟨-((x:ℤ)+a),by unfold argument at hz; linarith⟩
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_eq_left hd] at hb
  omega

def interval (N : ℕ) [NeZero N] (χ : ℝ → ℝ) (W b : ℕ) (R : ℝ) (h : α → ℤ) :=
  average fun x : ZMod N => ∏ i, localWeight χ W R (argument W b (h i) x.val).natAbs

def frequency (N : ℕ) [NeZero N] (W b : ℕ) (h : α → ℤ) (D : α → ℕ × ℕ) :=
  average fun x : ZMod N => ∏ i, test (argument W b (h i) x.val) (D i)

theorem expand_interval [NeZero N] (hχ : Cutoff χ) (hR : 1 < R) (hw : 1 < W)
    (hb : Nat.Coprime W b) (h : α → ℤ) :
    interval N χ W b R h = scale W R ^ Fintype.card α *
      ∑ D ∈ tuples α R, multiplier χ R D * frequency N W b h D := by
  unfold interval frequency
  simp_rw [expand hχ hR W (fun i => argument W b (h i) _) (fun _ => argument_ne hw hb _ _),
    average_const_mul,PrimeLattice.CoherentDensification.average_finset_sum,average_const_mul]

end Progressions.Selberg
