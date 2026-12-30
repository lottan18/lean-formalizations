import LottTheorems.Cubes.UnitSums

/-!
# Vanishing of the cubic sum over primitive residue classes

Fan, Lott, Magyar, Matolcsi and Ruzsa, *On the van der Corput property for
cubes*, arXiv:2611.05267v2, Lemma 3.1. Averaging the unit variable under
multiplication by `1 + d*t` gives a common proof for all primes.
-/

open scoped BigOperators
open Finset

namespace LottTheorems.Cubes

private theorem sum_unit_cubes_vanish {q : ℕ} [NeZero q] (a d : ZMod q)
    (ha : IsUnit a) (h₃ : d ^ 3 = 0) (h₂ : 3 * d ^ 2 = 0) (h₁ : 3 * d ≠ 0) :
    ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q)^3) = 0 := by
  classical
  have unitShift (t : ZMod q) : IsUnit (1 + d*t) :=
    IsNilpotent.isUnit_one_add ⟨3, by rw [mul_pow, h₃, zero_mul]⟩
  let f (u : (ZMod q)ˣ) := ZMod.stdAddChar (a * (u : ZMod q)^3)
  let v (t : ZMod q) := (unitShift t).unit
  have perm (t : ZMod q) : ∑ u, f (u * v t) = ∑ u, f u :=
    Equiv.sum_comp (Equiv.mulRight (v t)) f
  have linear (t : ZMod q) : (1 + d*t)^3 = 1 + 3*d*t := by
    calc
      _ = 1 + 3*d*t + (3*d^2)*t^2 + d^3*t^3 := by ring
      _ = _ := by rw [h₂, h₃]; ring
  have inner (u : (ZMod q)ˣ) : ∑ t, f (u * v t) = 0 := by
    let b := a * (u : ZMod q)^3
    have hb : IsUnit b := ha.mul (u.isUnit.pow 3)
    have hn : b * (3*d) ≠ 0 := fun h ↦ h₁ (hb.mul_left_cancel (by simpa using h))
    have phase (t : ZMod q) :
        f (u * v t) = ZMod.stdAddChar b * ZMod.stdAddChar (t * (b * (3*d))) := by
      simp only [f, Units.val_mul, mul_pow, v, IsUnit.unit_spec, linear]
      rw [← AddChar.map_add_eq_mul]
      congr 1
      dsimp [b]
      ring
    simp_rw [phase]
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), if_neg hn]
    simp
  have total : (q : ℂ) * (∑ u, f u) = 0 := by
    calc
      _ = ∑ _t : ZMod q, ∑ u, f u := by simp [nsmul_eq_mul]
      _ = ∑ t : ZMod q, ∑ u, f (u * v t) := by simp_rw [perm]
      _ = ∑ u, ∑ t, f (u * v t) := Finset.sum_comm
      _ = 0 := by simp_rw [inner]; simp
  exact (mul_eq_zero.mp total).resolve_left (by exact_mod_cast NeZero.ne q)


/-- A sufficiently high power of p is zero modulo p^s. -/
private theorem power_zero {p s r : ℕ} (hr : s ≤ r) :
    (p : ZMod (p^s))^r = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow _ hr

/-- The first assertion of Lemma 3.1, for primes other than 3. -/
theorem unitCubicMean_eq_zero_of_ne_three {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {s : ℕ} (hs : 2 ≤ s) (a : ZMod (p^s)) (ha : IsUnit a) :
    unitCubicMean a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  let d : ZMod (p^(2+k)) := (p : ZMod (p^(2+k)))^(1+k)
  have h₃ : d^3 = 0 := by
    dsimp [d]
    rw [← pow_mul]
    exact power_zero (by omega)
  have h₂ : 3*d^2 = 0 := by
    dsimp [d]
    rw [← pow_mul, power_zero (by omega : 2+k ≤ (1+k)*2), mul_zero]
  have h₁ : 3*d ≠ 0 := by
    intro h
    have hn : p^(2+k) ∣ 3*p^(1+k) := (ZMod.natCast_eq_zero_iff _ _).1 (by
      push_cast
      exact h)
    have hf : 2+k = (1+k)+1 := by omega
    rw [hf, pow_succ, mul_comm 3] at hn
    have pp := Fact.out (p := p.Prime)
    have hd : p ∣ 3 := Nat.dvd_of_mul_dvd_mul_left (pow_pos pp.pos _) hn
    exact hp3 ((Nat.dvd_prime_two_le Nat.prime_three pp.two_le).1 hd)
  rw [unitCubicMean, sum_unit_cubes_vanish a d ha h₃ h₂ h₁, zero_div]

/-- The exceptional prime in Lemma 3.1 requires one additional power. -/
theorem unitCubicMean_eq_zero_three {s : ℕ} (hs : 3 ≤ s) (a : ZMod (3^s)) (ha : IsUnit a) :
    unitCubicMean a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  let d : ZMod (3^(3+k)) := (3 : ZMod (3^(3+k)))^(1+k)
  have h₃ : d^3 = 0 := by
    dsimp [d]
    rw [← pow_mul]
    exact power_zero (p := 3) (by omega)
  have h₂ : 3*d^2 = 0 := by
    dsimp [d]
    rw [← pow_mul, mul_comm, ← pow_succ]
    exact power_zero (p := 3) (by omega)
  have h₁ : 3*d ≠ 0 := by
    intro h
    have hn : 3^(3+k) ∣ 3^((1+k)+1) := (ZMod.natCast_eq_zero_iff _ _).1 (by
      push_cast
      simpa [d, pow_succ, mul_comm] using h)
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).1 hn
    omega
  rw [unitCubicMean, sum_unit_cubes_vanish a d ha h₃ h₂ h₁, zero_div]

end LottTheorems.Cubes
