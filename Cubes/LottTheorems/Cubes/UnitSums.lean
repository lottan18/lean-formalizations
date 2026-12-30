import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! # Cubic sums over units

Fan, Lott, Magyar, Matolcsi and Ruzsa, arXiv:2611.05267v2, §3.2.
The sums are real for every modulus. At a prime congruent to 2 modulo 3
the cubic map permutes the units, giving the exact first-level value.
-/

namespace LottTheorems.Cubes
noncomputable section
open scoped ComplexConjugate

/-- The normalized cubic character sum on the units modulo `q`. For
`q = p ^ s` this is the paper's `U_{p^s}(a)`. -/
def unitCubicMean {q : ℕ} [NeZero q] (a : ZMod q) : ℂ :=
  (∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) ^ 3)) / (q.totient : ℂ)

private lemma conj_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change conj (ZMod.toCircle x : ℂ) = ↑(ZMod.toCircle (-x))
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Negation permutes the units and conjugates the phase. -/
theorem unitCubicMean_conj {q : ℕ} [NeZero q] (a : ZMod q) :
    conj (unitCubicMean a) = unitCubicMean a := by
  unfold unitCubicMean
  rw [map_div₀, map_sum]
  simp only [map_natCast]
  congr 1
  calc
    _ = ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * ((-u : (ZMod q)ˣ) : ZMod q) ^ 3) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [conj_stdAddChar]
      congr 1
      push_cast
      ring
    _ = _ := Equiv.sum_comp (Equiv.neg (ZMod q)ˣ)
      (fun u : (ZMod q)ˣ => ZMod.stdAddChar (a * (u : ZMod q) ^ 3))

theorem unitCubicMean_im {q : ℕ} [NeZero q] (a : ZMod q) :
    (unitCubicMean a).im = 0 := by
  exact Complex.conj_eq_iff_im.mp (unitCubicMean_conj a)

theorem norm_unitCubicMean_le_one {q : ℕ} [NeZero q] (a : ZMod q) :
    ‖unitCubicMean a‖ ≤ 1 := by
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [unitCubicMean, norm_div, Complex.norm_natCast, div_le_iff₀ ht, one_mul]
  calc
    _ ≤ ∑ u : (ZMod q)ˣ, ‖ZMod.stdAddChar (a * (u : ZMod q) ^ 3)‖ := norm_sum_le _ _
    _ = (q.totient : ℝ) := by
      simp only [ZMod.stdAddChar_apply, Circle.norm_coe, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]

/-- In particular the real value belongs to the paper's interval. -/
theorem unitCubicMean_re_mem {q : ℕ} [NeZero q] (a : ZMod q) :
    (unitCubicMean a).re ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_unitCubicMean_le_one a))

private lemma sum_field_eq_zero_add_units {p : ℕ} [Fact p.Prime] (f : ZMod p → ℂ) :
    ∑ x, f x = f 0 + ∑ u : (ZMod p)ˣ, f (u : ZMod p) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne f 0]
  congr 1
  exact (unitsEquivNeZero.sum_comp (fun v : {x : ZMod p // x ≠ 0} => f v.val)).symm

private lemma sum_cube_units_eq_neg_one {p : ℕ} [hp : Fact p.Prime] (hp₂ : p % 3 = 2)
    (a : ZMod p) (ha : a ≠ 0) :
    ∑ u : (ZMod p)ˣ, ZMod.stdAddChar (a * (u : ZMod p) ^ 3) = -1 := by
  have hcop : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out,
      Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
    omega
  have hlinear : ∑ x : ZMod p, ZMod.stdAddChar (a * x) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ha)
  rw [sum_field_eq_zero_add_units] at hlinear
  simp only [mul_zero, AddChar.map_zero_eq_one] at hlinear
  calc
    _ = ∑ u : (ZMod p)ˣ, ZMod.stdAddChar (a * (u : ZMod p)) :=
      (powCoprime hcop).sum_comp (fun u : (ZMod p)ˣ => ZMod.stdAddChar (a * (u : ZMod p)))
    _ = -1 := by linear_combination hlinear

/-- First-level factor for primes congruent to 2 modulo 3, including 2. -/
theorem unitCubicMean_prime_two_mod_three {p : ℕ} [hp : Fact p.Prime] (hp₂ : p % 3 = 2)
    (a : ZMod p) (ha : a ≠ 0) :
    unitCubicMean a = -1 / ((p : ℂ) - 1) := by
  rw [unitCubicMean, sum_cube_units_eq_neg_one hp₂ a ha, Nat.totient_prime hp.out,
    Nat.cast_sub hp.out.one_le, Nat.cast_one]

/-- Reinstating the zero residue makes the complete cubic sum vanish. -/
theorem sum_cube_prime_two_mod_three {p : ℕ} [Fact p.Prime] (hp₂ : p % 3 = 2)
    (a : ZMod p) (ha : a ≠ 0) :
    ∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 3) = 0 := by
  rw [sum_field_eq_zero_add_units]
  simp [sum_cube_units_eq_neg_one hp₂ a ha]

end
end LottTheorems.Cubes
