import Mathlib.Analysis.Fourier.ZMod
import LottTheorems.Cubes.Local
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # The divisor and prime-power formulas for the Ramanujan weight (16) -/
namespace LottTheorems.Cubes
noncomputable section
open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

def ramanujanProduct (d n : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, primePowerRamanujan p n (d.factorization p)

private def divisorWeight (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun f => if f ∣ n then (f : ℝ) else 0, by simp⟩

private lemma divisorWeight_mult (n : ℕ) : (divisorWeight n).IsMultiplicative := by
  refine ⟨by simp [divisorWeight], ?_⟩
  intro d e hc
  have iff : d * e ∣ n ↔ d ∣ n ∧ e ∣ n :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [divisorWeight, ArithmeticFunction.coe_mk, iff, Nat.cast_mul]
  split_ifs <;> simp_all

private def divisorWeightMobius (n : ℕ) : ArithmeticFunction ℝ :=
  divisorWeight n * (moebius : ArithmeticFunction ℝ)

private lemma divisorWeightMobius_mult (n : ℕ) : (divisorWeightMobius n).IsMultiplicative :=
  (divisorWeight_mult n).mul isMultiplicative_moebius.intCast

private lemma divisorWeightMobius_primePower {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    divisorWeightMobius n (p^k) = primePowerRamanujan p n k := by
  have hconv : divisorWeightMobius n * (ζ : ArithmeticFunction ℝ) = divisorWeight n := by
    rw [divisorWeightMobius, mul_assoc, coe_moebius_mul_coe_zeta, mul_one]
  have hsum (j : ℕ) : (∑ i ∈ Finset.range (j+1), divisorWeightMobius n (p^i)) =
      divisorWeight n (p^j) := by
    rw [← Nat.sum_divisors_prime_pow hp, ← coe_mul_zeta_apply, hconv]
  cases k with
  | zero => simpa [primePowerRamanujan] using (divisorWeightMobius_mult n).map_one
  | succ k =>
    have h := hsum (k+1)
    rw [Finset.sum_range_succ, hsum k] at h
    simp only [primePowerRamanujan]
    exact eq_sub_of_add_eq' (by simpa [divisorWeight] using h)

theorem ramanujanProduct_eq_divisor_sum {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    ramanujanProduct d n = ∑ f ∈ d.divisors,
      (if f ∣ n then (f : ℝ) else 0) * (moebius (d/f) : ℝ) := by
  calc
    _ = divisorWeightMobius n d := by
      rw [(divisorWeightMobius_mult n).multiplicative_factorization _ hd]
      exact Finset.prod_congr d.support_factorization.symm fun p hp =>
        (divisorWeightMobius_primePower (Nat.prime_of_mem_primeFactors hp) n _).symm
    _ = _ := by
      rw [divisorWeightMobius, ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun x y => divisorWeight n x * ((moebius : ArithmeticFunction ℝ) y))]
      rfl

/-- The phase e(ξ n) of a real linear twist. -/
def linearPhase (ξ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * ξ * n : ℝ) : ℂ) * Complex.I)

/-- A complete family of linear twists detects divisibility. -/
theorem linearPhase_orthogonality {f : ℕ} [NeZero f] (n : ℕ) :
    ∑ j : ZMod f, linearPhase ((j.val : ℝ) / f) n = if f ∣ n then (f : ℂ) else 0 := by
  have hchar (j : ZMod f) :
      ZMod.stdAddChar (j * (n : ZMod f)) = linearPhase ((j.val : ℝ)/f) n := by
    have he : j * (n : ZMod f) = ((j.val * n : ℕ) : ZMod f) := by simp
    rw [he, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, linearPhase]
    congr 1
    push_cast
    ring
  have h : ∑ j : ZMod f, ZMod.stdAddChar (j * (n : ZMod f)) =
      (if (n : ZMod f) = 0 then (f : ℂ) else 0) := by
    simpa using AddChar.sum_mulShift (n : ZMod f) (ZMod.isPrimitive_stdAddChar f)
  simpa only [hchar, ZMod.natCast_eq_zero_iff] using h

open Finset

theorem linearPhase_range_orthogonality {f : ℕ} (hf : f ≠ 0) (n : ℕ) :
    ∑ j ∈ range f, linearPhase ((j : ℝ) / f) n = if f ∣ n then (f : ℂ) else 0 := by
  let : NeZero f := ⟨hf⟩
  rw [← linearPhase_orthogonality]
  exact sum_bij' (fun j _ ↦ (j : ZMod f)) (fun j _ ↦ j.val)
    (fun _ _ ↦ mem_univ _) (fun j _ ↦ mem_range.mpr (ZMod.val_lt j))
    (fun j hj ↦ ZMod.val_natCast_of_lt (mem_range.mp hj)) (fun j _ ↦ by simp)
    (fun j hj ↦ by rw [ZMod.val_natCast_of_lt (mem_range.mp hj)])

private theorem coprime_indicator {d : ℕ} (hd : d ≠ 0) (r : ℕ) :
    (if d.Coprime r then (1:ℂ) else 0) =
      ∑ h ∈ d.divisors, if h ∣ r then (moebius h : ℂ) else 0 := by
  have he : d.divisors.filter (· ∣ r) = (d.gcd r).divisors := by
    ext h
    simp [Nat.mem_divisors, hd, Nat.gcd_ne_zero_left hd, Nat.dvd_gcd_iff]
  rw [← sum_filter, he]
  simp only [Nat.coprime_iff_gcd_eq_one]
  change _ = ∑ h ∈ (d.gcd r).divisors, (moebius : ArithmeticFunction ℂ) h
  rw [← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta, one_apply]

private theorem sum_multiples_linearPhase {d : ℕ} (hd : d ≠ 0) (n : ℕ)
    {h : ℕ} (hh : h ∈ d.divisors) :
    ∑ r ∈ (range d).filter (h ∣ ·), linearPhase ((r:ℝ) / d) n =
      if d/h ∣ n then ((d/h : ℕ) : ℂ) else 0 := by
  have hhd := Nat.dvd_of_mem_divisors hh
  have hh₀ := Nat.pos_of_mem_divisors hh
  have hfac := Nat.div_mul_cancel hhd
  have hf : d / h ≠ 0 := by
    intro he
    exact hd (by simpa [he] using hfac.symm)
  rw [← linearPhase_range_orthogonality hf]
  symm
  apply sum_bij' (fun j _ ↦ j*h) (fun r _ ↦ r/h)
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr (by
      simpa [hfac] using Nat.mul_lt_mul_of_pos_right (mem_range.mp hj) hh₀), dvd_mul_left h j⟩
  · intro r hr
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hh₀).mpr (by
      rw [hfac]; exact mem_range.mp (mem_filter.mp hr).1))
  · exact fun _ _ ↦ Nat.mul_div_cancel _ hh₀
  · exact fun _ hr ↦ Nat.div_mul_cancel (mem_filter.mp hr).2
  · intro j _
    congr 1
    rw [Nat.cast_mul, div_eq_div_iff (by positivity) (by positivity)]
    have e : ((d/h:ℕ) : ℝ)*h = d := by exact_mod_cast hfac
    linear_combination -(j:ℝ) * e

/-- Formula (16). Primitive characters give exactly the same c_d(n)
as the product of prime-power Ramanujan sums. -/
theorem ramanujanProduct_eq_primitive_sum {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    (ramanujanProduct d n : ℂ) =
      ∑ r ∈ (range d).filter (d.Coprime ·), linearPhase ((r:ℝ) / d) n := by
  let T (f h : ℕ) := (if f ∣ n then (f:ℂ) else 0) * (moebius h : ℂ)
  calc
    _ = ∑ f ∈ d.divisors, T f (d/f) := by
      rw [ramanujanProduct_eq_divisor_sum hd, Complex.ofReal_sum]
      exact sum_congr rfl fun f _ ↦ by split_ifs <;> simp_all [T]
    _ = ∑ h ∈ d.divisors, T (d/h) h := by
      rw [← Nat.sum_divisorsAntidiagonal T, Nat.sum_divisorsAntidiagonal' T]
    _ = ∑ h ∈ d.divisors, ∑ r ∈ range d,
          linearPhase ((r:ℝ) / d) n * (if h ∣ r then (moebius h : ℂ) else 0) := by
      apply sum_congr rfl
      intro h hh
      simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul,
        sum_multiples_linearPhase hd n hh, T]
    _ = _ := by
      rw [sum_comm, sum_filter]
      simp_rw [← mul_sum, ← coprime_indicator hd, mul_ite, mul_one, mul_zero]

/-- The comparison of φ(d) with the mass in (30), from (16) at zero. -/
theorem totient_le_moebius_mass {d : ℕ} (hd : d ≠ 0) :
    (d.totient : ℝ) ≤ ∑ f ∈ d.divisors, |(moebius (d/f) : ℝ)| * f := by
  have he : (d.totient : ℝ) = ramanujanProduct d 0 := by
    apply Complex.ofReal_injective
    rw [ramanujanProduct_eq_primitive_sum hd]
    simp [Nat.totient, linearPhase]
  rw [he, ramanujanProduct_eq_divisor_sum hd]
  exact sum_le_sum fun f _ ↦ by
    rw [if_pos (dvd_zero f), mul_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

end
end LottTheorems.Cubes
