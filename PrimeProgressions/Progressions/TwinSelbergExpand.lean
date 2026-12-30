import Progressions.SelbergExpand
import Progressions.TwinSelbergDensity

/-! # Selberg expansion with site-dependent residues

We use the actual signed arguments W(x+hᵢ)+bᵢ in the divisor tests.
The prime congruence at p is imposed only at the sites where p occurs
in at least one member of the pair of squarefree divisors.
-/

open Finset PrimeLattice.IndependentBases PrimeLattice.BoxDuals
noncomputable section
namespace Progressions.Selberg

variable {α : Type} [Fintype α] {χ : ℝ → ℝ} {W N : ℕ} {R : ℝ}
  {D : α → ℕ × ℕ} {b : α → ℕ}

def sitePrimeTest (W : ℕ) (b : α → ℕ) (h : α → ℤ) (D : α → ℕ × ℕ) (p x : ℕ) : ℝ :=
  if ∀ i ∈ active D p, (p:ℤ) ∣ argument W (b i) (h i) x then 1 else 0

theorem site_test_product (hd : SquarefreeTuple D) (W : ℕ) (b : α → ℕ) (h : α → ℤ) (x : ℕ) :
    (∏ i, test (argument W (b i) (h i) x) (D i)) =
      periodicProduct (modulus D).primeFactors (sitePrimeTest W b h D) x := by
  unfold periodicProduct sitePrimeTest test
  simp only [argument_mod]
  by_cases hc : ∀ i, ((D i).1:ℤ) ∣ argument W (b i) (h i) x ∧
      ((D i).2:ℤ) ∣ argument W (b i) (h i) x
  · rw [prod_ite_of_true (fun i _ => hc i),prod_ite_of_true ((tests_iff hd _).mp hc),
      prod_const_one,prod_const_one]
  · have hp := mt (tests_iff hd _).mpr hc
    push Not at hp hc
    obtain ⟨i,hi⟩ := hc
    obtain ⟨p,hp,hp'⟩ := hp
    rw [prod_eq_zero (mem_univ i) (if_neg (fun h => hi h.1 h.2))]
    symm
    exact prod_eq_zero hp (if_neg (by simpa using hp'))

theorem site_density_error [NeZero N] (hd : SquarefreeTuple D) (W : ℕ) (b : α → ℕ) (h : α → ℤ) :
    |(average fun x : ZMod N => ∏ i, test (argument W (b i) (h i) x.val) (D i)) -
        ∏ p ∈ (modulus D).primeFactors, siteDensity W b h p (active D p)| ≤ modulus D / (N:ℝ) := by
  simp_rw [site_test_product hd]
  apply le_trans (mean_error (N:=N) (P:=(modulus D).primeFactors)
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1) (sitePrimeTest W b h D)
    (fun _ _ _ => by unfold sitePrimeTest; split <;> simp))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (Nat.le_of_dvd (modulus_pos hd) (Nat.prod_primeFactors_dvd _))


def siteInterval (N : ℕ) [NeZero N] (χ : ℝ → ℝ) (W : ℕ) (b : α → ℕ) (R : ℝ) (h : α → ℤ) :=
  average fun x : ZMod N => ∏ i, localWeight χ W R (argument W (b i) (h i) x.val).natAbs

def siteFrequency (N : ℕ) [NeZero N] (W : ℕ) (b : α → ℕ) (h : α → ℤ) (D : α → ℕ × ℕ) :=
  average fun x : ZMod N => ∏ i, test (argument W (b i) (h i) x.val) (D i)

theorem site_expand_interval [NeZero N] (hχ : Cutoff χ) (hR : 1 < R) (hw : 1 < W)
    (hb : ∀ i, Nat.Coprime W (b i)) (h : α → ℤ) :
    siteInterval N χ W b R h = scale W R ^ Fintype.card α *
      ∑ D ∈ tuples α R, multiplier χ R D * siteFrequency N W b h D := by
  unfold siteInterval siteFrequency
  simp_rw [expand hχ hR W (fun i => argument W (b i) (h i) _) (fun i => argument_ne hw (hb i) _ _),
    average_const_mul,PrimeLattice.CoherentDensification.average_finset_sum,average_const_mul]

end Progressions.Selberg
