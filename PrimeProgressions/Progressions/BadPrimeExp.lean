import Progressions.BadPrimeResidues
import Progressions.Scales

/-! The exponential majorant and the exceptional-prime term from the
argument in Lott–Ponagandla §6. We derive the majorant by adding primes in
increasing order and using the existing finite Mertens bound. -/

open Finset Real PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BadPrime
open PrimeBounds

variable {p w C : ℕ} {S : Finset ℕ} {Z : ℝ}

def mass (S : Finset ℕ) := ∑ p ∈ S, (p:ℝ)⁻¹

theorem mass_nonneg (S : Finset ℕ) : 0 ≤ mass S := sum_nonneg fun _ _ => by positivity

theorem exp_inv_le (hp : p.Prime) :
    exp (p:ℝ)⁻¹ ≤ (1 - (p:ℝ)⁻¹)⁻¹ := by
  have he : 1 - (p:ℝ)⁻¹ ≤ exp (-(p:ℝ)⁻¹) := by
    linarith [Real.add_one_le_exp (-(p:ℝ)⁻¹)]
  rw [exp_neg] at he
  exact (le_inv_comm₀ (exp_pos _) (by linarith [inv_prime_le_half hp])).mpr he

theorem exp_mass_le (hs : S ⊆ smallPrimes Z) (hz : 2 ≤ Z) :
    exp (mass S) ≤ mertensConstant * log Z := by
  rw [mass,Real.exp_sum]
  apply le_trans _ (mertens_upper hz)
  apply le_trans (b := ∏ p ∈ smallPrimes Z, exp (p:ℝ)⁻¹)
  · exact prod_le_prod_of_subset_of_one_le hs (fun _ _ => (exp_pos _).le)
      (fun p _ _ => Real.one_le_exp (by positivity))
  exact prod_le_prod (fun _ _ => (exp_pos _).le) fun p hp =>
    exp_inv_le (mem_smallPrimes.mp hp).1

theorem exp_increment (x y : ℝ) : exp (x+y) - exp x ≤ y * exp (x+y) := by
  have hb := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (exp_pos (x+y)).le
  rw [← Real.exp_add,show -y + (x+y) = x by ring] at hb
  linarith

def factor (k : ℕ) := (k:ℝ) * mertensConstant ^ k
def weight (k p : ℕ) := factor k * ((log p)^k / (p:ℝ))

theorem factor_nonneg (k : ℕ) : 0 ≤ factor k :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg mertensConstant_pos.le _)

theorem weight_nonneg (k p : ℕ) : 0 ≤ weight k p := by
  cases p with
  | zero => simp [weight]
  | succ p =>
    have hh : 0 ≤ log (p.succ:ℝ) := log_nonneg (by exact_mod_cast Nat.succ_pos p)
    unfold weight
    have := factor_nonneg k
    positivity

/-- A finite, explicit version of the exponential estimate. -/
theorem exp_majorant (k : ℕ) (hs : ∀ p ∈ S, p.Prime) :
    exp ((k:ℝ)*mass S) - 1 ≤ ∑ p ∈ S, weight k p := by
  induction S using Finset.induction_on_max with
  | empty => simp [mass]
  | insert p S hmax ih =>
    have hp := hs p (mem_insert_self _ _)
    have hne : p ∉ S := fun h => (hmax p h).false
    have hi := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have hb : insert p S ⊆ smallPrimes p := by
      intro q hq
      refine mem_smallPrimes.mpr ⟨hs q hq,Nat.cast_le.mpr ?_⟩
      rcases mem_insert.mp hq with rfl|h
      · exact le_rfl
      · exact (hmax q h).le
    have h₁ : exp ((k:ℝ) * mass (insert p S)) ≤ (mertensConstant * log p)^k := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le
        (exp_mass_le hb (by exact_mod_cast hp.two_le)) _
    have hx : (k:ℝ)*mass (insert p S) = (k:ℝ)*mass S + k*(p:ℝ)⁻¹ := by
      rw [mass,sum_insert hne,mass,add_comm,mul_add]
    have h₂ := exp_increment ((k:ℝ)*mass S) (k*(p:ℝ)⁻¹)
    rw [← hx] at h₂
    have hw : exp ((k:ℝ)*mass (insert p S)) - exp ((k:ℝ)*mass S) ≤ weight k p := by
      apply h₂.trans
      apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (k:ℝ)*(p:ℝ)⁻¹)).trans_eq
      rw [weight,factor,mul_pow,div_eq_mul_inv]
      ring
    rw [sum_insert hne]
    linarith

/-- Prime divisors above the small cutoff of a single fixed coefficient. -/
theorem exceptional {c : ℤ} (hw : 1 < w) (hc : c ≠ 0)
    (hb : c.natAbs ≤ (primorial w)^C)
    (hs : ∀ p ∈ S, p.Prime ∧ w < p ∧ (p:ℤ) ∣ c) :
    mass S ≤ (C:ℝ) * log 4 / log w := by
  have hdiv : ∏ p ∈ S, p ∣ c.natAbs := by
    have hh := prod_prime_pow_dvd (s := S) (v := fun _ => 1) (M := c.natAbs)
      (fun p hp => (hs p hp).1) (fun p hp => by
        rw [pow_one,← Int.natAbs_natCast p,Int.natAbs_dvd_natAbs]
        exact (hs p hp).2.2)
    simpa only [pow_one] using hh
  have hsize : w^S.card ≤ (4^w)^C := by
    calc
      _ = ∏ _p ∈ S, w := (prod_const _).symm
      _ ≤ ∏ p ∈ S, p := prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2.1.le)
      _ ≤ _ := (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hdiv).trans
        (hb.trans (Nat.pow_le_pow_left (primorial_le_four_pow w) C))
  have hw' : 1 < (w:ℝ) := by exact_mod_cast hw
  have hw0 : 0 < (w:ℝ) := by linarith
  have hlog := log_le_log (by positivity : 0 < (w:ℝ)^S.card)
    (by exact_mod_cast hsize : (w:ℝ)^S.card ≤ ((4:ℝ)^w)^C)
  rw [log_pow,log_pow,log_pow] at hlog
  apply le_trans (b := ∑ _p ∈ S, (w:ℝ)⁻¹)
  · exact sum_le_sum fun p hp =>
      inv_anti₀ hw0 (Nat.cast_le.mpr (hs p hp).2.1.le)
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_div_iff₀ hw0 (log_pos hw')]
  linarith

end Progressions.BadPrime

