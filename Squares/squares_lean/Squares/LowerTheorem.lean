import Squares.LowerAsymptotic
import ExternalPNT.ArithmeticProgressionChebyshevPNT

/-!
# The lower-bound theorem

The prime-number theorem in the reduced residue class `3 mod 4` supplies
the only distributional input. Every measure and analytic estimate used
below is constructed and proved in the imported project modules.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace Squares.LowerTheorem

def eligiblePrimes (y : ℝ) : Finset ℕ :=
  (Finset.Iic ⌊y⌋₊).filter (fun p => p.Prime ∧ p % 4 = 3)

theorem eligiblePrimes_prime (y : ℝ) : ∀ p ∈ eligiblePrimes y, p.Prime := by
  intro p hp
  exact (Finset.mem_filter.mp hp).2.1

theorem eligiblePrimes_mod (y : ℝ) : ∀ p ∈ eligiblePrimes y, p % 4 = 3 := by
  intro p hp
  exact (Finset.mem_filter.mp hp).2.2

theorem eligiblePrimes_bound (y : ℝ) (hy : 0 ≤ y) :
    ∀ p ∈ eligiblePrimes y, (p : ℝ) ≤ y := by
  intro p hp
  have hfloor : p ≤ ⌊y⌋₊ := Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1
  exact (by exact_mod_cast hfloor : (p : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le hy)

theorem eligiblePrimes_log_sum (y : ℝ) :
    (∑ p ∈ eligiblePrimes y, Real.log (p : ℝ)) = Erdos279.progressionTheta 4 3 y := by
  simp only [eligiblePrimes, Erdos279.progressionTheta, Finset.sum_filter]
  norm_num only [Nat.reduceMod]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hprime : p.Prime <;> by_cases hmod : p % 4 = 3 <;> simp [hprime, hmod]

theorem eventual_prime_mass : ∀ᶠ X : ℕ in atTop,
    Real.log (X : ℝ) / Real.log (Real.log (X : ℝ)) ≤
      ∑ p ∈ eligiblePrimes (LowerAnalytic.primeCutoff (X : ℝ)), Real.log (p : ℝ) := by
  have hpnt : Asymptotics.IsEquivalent atTop (Erdos279.progressionTheta 4 3)
      (fun y : ℝ => y / 2) := by
    have hphi : Nat.totient 4 = 2 := by decide
    simpa [hphi] using Erdos279.progressionTheta_isEquivalent (by norm_num : 0 < (4 : ℕ))
      (by norm_num : Nat.Coprime 3 4)
  have hquarter := LowerAsymptotic.eventual_quarter_bound hpnt
  filter_upwards [LowerAsymptotic.primeCutoff_tendsto_atTop.eventually hquarter] with X hX
  rw [eligiblePrimes_log_sum]
  calc
    Real.log (X : ℝ) / Real.log (Real.log (X : ℝ)) =
        LowerAnalytic.primeCutoff (X : ℝ) / 4 := by
      unfold LowerAnalytic.primeCutoff
      ring
    _ ≤ _ := hX

theorem eventual_witness_lower_bound : ∀ᶠ X : ℕ in atTop,
    ∀ a₀ : ℝ, ∀ a : ℕ → ℝ, IsSquareWitness X a₀ a →
      Real.exp (-LowerAnalytic.lowerConstant * decayScale X) ≤ a₀ := by
  filter_upwards [eventual_prime_mass, eventually_ge_atTop 2,
    LowerAsymptotic.loglog_tendsto_atTop.eventually_ge_atTop 1,
    LowerAsymptotic.primeCutoff_tendsto_atTop.eventually_ge_atTop 0]
    with X hmass hX hB hcut
  intro a₀ a hP
  exact LowerMeasure.witness_lower_bound_from_prime_mass hP hX hB
    (eligiblePrimes (LowerAnalytic.primeCutoff (X : ℝ)))
    (eligiblePrimes_prime _) (eligiblePrimes_mod _) (eligiblePrimes_bound _ hcut) hmass

/-- Theorem 1.3, with no remaining analytic or arithmetic hypotheses. -/
theorem lowerBoundClaim : LowerBoundClaim :=
  LowerAsymptotic.lowerBoundClaim_of_eventual_witness_bound eventual_witness_lower_bound

end Squares.LowerTheorem
