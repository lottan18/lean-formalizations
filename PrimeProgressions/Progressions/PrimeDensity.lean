import PrimeGapsTheory.NumberTheory.PNT
import Progressions.PrimeLatticePaper

open Filter Real
open scoped Topology

namespace Progressions.Lattice

/-- The prime number theorem gives the fixed density used in (2.1),
since the dimension is fixed before the side length tends to infinity. -/
theorem density_pnt (d : ℕ) :
    ∀ᶠ X : ℕ in atTop, (3 / 4 : ℝ) * volume d d X ≤ (primeBox d X).card := by
  obtain ⟨C, N₀, hπ⟩ := PNT.primeCounting
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun X : ℕ => 1 - C / log X) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := C)).div_atTop hlog)
  filter_upwards [eventually_ge_atTop N₀, ht.eventually_const_lt zero_lt_one,
    (ht.pow d).eventually_const_lt (show (3 / 4 : ℝ) < 1 ^ d by rw [one_pow]; norm_num)]
    with X hX hpos hpow
  have hl : (1 - C / log X) * (X / log X) ≤ (Nat.primeCounting X : ℝ) := by
    calc
      _ = X / log X - C * X / log X ^ 2 := by ring
      _ ≤ _ := by linarith only [(abs_le.mp (hπ X hX)).1]
  have h0 := div_nonneg (Nat.cast_nonneg (α := ℝ) X) (log_natCast_nonneg X)
  rw [box_card, Nat.cast_pow, volume, ← div_pow]
  refine le_trans (mul_le_mul_of_nonneg_right hpow.le (pow_nonneg h0 d)) ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hpos.le h0) hl d

end Progressions.Lattice
