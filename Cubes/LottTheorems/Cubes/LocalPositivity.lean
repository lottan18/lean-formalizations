import LottTheorems.Cubes.LocalAverage
import LottTheorems.Cubes.PrimeGauss

namespace LottTheorems.Cubes

/-- Fan–Lott–Magyar–Matolcsi–Ruzsa, Lemma 3.2, with the weights chosen in (12).
The actual modular average (9) is nonnegative at every primitive numerator. -/
theorem localCubicMean_nonneg (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : ¬p ∣ a) (m : ℕ) :
    (localCubicMean p m a).im = 0 ∧ 0 ≤ (localCubicMean p m a).re :=
  localCubicMean_nonneg_of_prime_bound p ha
    (unitCubicMean_prime_lower (a : ZMod p) ((ZMod.natCast_eq_zero_iff a p).not.mpr ha)) m

end LottTheorems.Cubes
