import LottTheorems.Cubes.MajorArcSummation
import LottTheorems.Cubes.DivisorCubicMean
import LottTheorems.Cubes.Ramanujan
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # Major-arc approximation of the cubic exponential sum

Fan–Lott–Magyar–Matolcsi–Ruzsa, Lemma 4.2. -/

open Finset MeasureTheory
namespace LottTheorems.Cubes
noncomputable section

/-- Triangle inequality for assembling the Möbius divisor terms in the
major-arc approximation. The coefficients may have either sign. -/
theorem norm_weight_sum_sub_model {ι : Type*} (S : Finset ι)
    (b : ι → ℝ) (T A : ι → ℂ) (I : ℂ) {B : ℝ} (_hB : 0 ≤ B) (f : ι → ℝ)
    (h : ∀ i ∈ S, ‖T i - I*A i‖ ≤ B*f i) :
    ‖(∑ i ∈ S, (b i : ℂ)*T i) - I * (∑ i ∈ S, (b i : ℂ)*A i)‖ ≤
      B * ∑ i ∈ S, |b i| * f i := by
  have he : (∑ i ∈ S, (b i : ℂ)*T i) - I * (∑ i ∈ S, (b i : ℂ)*A i) =
      ∑ i ∈ S, (b i : ℂ) * (T i-I*A i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |b i| * (B*f i) := mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
    _ = _ := by ring

private theorem divisorCubicMean_im {q : ℕ} [NeZero q] (a : ZMod q) (f : ℕ) :
    (divisorCubicMean a f).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold divisorCubicMean
  rw [map_div₀, map_sum]
  simp only [map_natCast]
  congr 1
  calc
    _ = ∑ x : ZMod q, ZMod.stdAddChar (a*((f : ZMod q)*(-x))^3) := by
      apply Finset.sum_congr rfl
      intro x _
      change starRingEnd ℂ (ZMod.toCircle _ : ℂ) = ↑(ZMod.toCircle _)
      have hx : a*((f : ZMod q)*(-x))^3 = -(a*((f : ZMod q)*x)^3) := by ring
      rw [hx, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
    _ = _ := Equiv.sum_comp (Equiv.neg (ZMod q)) (fun x => ZMod.stdAddChar (a*((f : ZMod q)*x)^3))

/-- The oscillating sum for one divisibility constraint. -/
def divisorOscillatingSum (X β : ℝ) {q : ℕ} [NeZero q] (a : ZMod q) (f : ℕ) : ℂ :=
  ∑ n ∈ range ⌊X⌋₊, oscillatingWeight X β (n+1) * ((f : ℂ) *
    (if f ∣ n+1 then ZMod.stdAddChar (a*((n+1 : ℕ) : ZMod q)^3) else 0))

/-- Lemma 4.2 for the divisor expansion. The outer coefficients b may have either sign.
The divisor mass on the right is the expression in (30). -/
theorem norm_divisor_expansion_sub_integral
    (S : Finset ℕ) (b : ℕ → ℝ) {X : ℝ} (hX : 0 < X) (β : ℝ)
    {q : ℕ} [NeZero q] (a : ZMod q) :
    ‖(∑ d ∈ S, (b d : ℂ) * ∑ f ∈ d.divisors,
        (ArithmeticFunction.moebius (d/f) : ℂ) * divisorOscillatingSum X β a f) -
      (∫ t in (0:ℝ)..X, oscillatingWeight X β t) *
      (∑ d ∈ S, (b d : ℂ) * ∑ f ∈ d.divisors,
        (ArithmeticFunction.moebius (d/f) : ℂ) * divisorCubicMean a f)‖ ≤
      ((42/X + 36*Real.pi* |β| *X^2) * (3*q)) *
      (∑ d ∈ S, |b d| * ∑ f ∈ d.divisors, |(ArithmeticFunction.moebius (d/f) : ℝ)| * f) := by
  let V := 42/X + 36*Real.pi* |β| *X^2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hB : 0 ≤ V*(3*q) := by positivity
  apply norm_weight_sum_sub_model S b _ _ _ hB
  intro d _
  have hh := norm_weight_sum_sub_model d.divisors (fun f ↦ (ArithmeticFunction.moebius (d/f) : ℝ))
    (divisorOscillatingSum X β a) (divisorCubicMean a) (∫ t in (0:ℝ)..X, oscillatingWeight X β t)
    hB (fun f => (f : ℝ)) (fun f hf => by
      have hfpos := Nat.pos_of_mem_divisors hf
      have hqpos := NeZero.pos q
      have h1 : (1 : ℝ) ≤ (f : ℝ)*(q : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hfpos.ne' hqpos.ne')
      apply (norm_sum_oscillating_cubic_divisors hX β hfpos a).trans
      change V*(2*(f:ℝ)*(q:ℝ)+1) ≤ V*(3*q)*f
      rw [mul_assoc V (3*(q:ℝ)) (f:ℝ)]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [h1]) hV)
  simpa using hh

/-- Taking real parts gives exactly the Archimedean factor J(βX³) times
the finite divisor expansion of the arithmetic factor. -/
theorem abs_re_divisor_expansion_sub_kernel
    (S : Finset ℕ) (b : ℕ → ℝ) {X : ℝ} (hX : 0 < X) (β : ℝ)
    {q : ℕ} [NeZero q] (a : ZMod q) :
    |(∑ d ∈ S, (b d : ℂ) * ∑ f ∈ d.divisors,
        (ArithmeticFunction.moebius (d/f) : ℂ) * divisorOscillatingSum X β a f).re -
      majorArcKernel (β*X^3) *
      (∑ d ∈ S, b d * ∑ f ∈ d.divisors,
        (ArithmeticFunction.moebius (d/f) : ℝ) * (divisorCubicMean a f).re)| ≤
      ((42/X + 36*Real.pi* |β| *X^2) * (3*q)) *
      (∑ d ∈ S, |b d| * ∑ f ∈ d.divisors, |(ArithmeticFunction.moebius (d/f) : ℝ)| * f) := by
  have h := (Complex.abs_re_le_norm _).trans (norm_divisor_expansion_sub_integral S b hX β a)
  simpa only [Complex.sub_re, Complex.mul_re, Complex.re_sum, Complex.im_sum,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
    Complex.intCast_im, divisorCubicMean_im, mul_zero, zero_mul, add_zero, sub_zero,
    Finset.sum_const_zero, integral_oscillatingWeight_re hX] using h

/-- The explicit error has the scale in Lemma 4.2. -/
theorem majorArcError_scale {X : ℝ} (hX : 0 < X) (β : ℝ) (q : ℕ) :
    (42/X + 36*Real.pi* |β| *X^2) * (3*q) ≤
      ((126+108*Real.pi)*(q/X)) * (1+|β| *X^3) := by
  calc
    _ = ((q:ℝ)/X) * (126 + 108*Real.pi*(|β| *X^3)) := by
      field_simp [hX.ne']
      ring
    _ ≤ ((q:ℝ)/X) * ((126+108*Real.pi)*(1+|β| *X^3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [Real.pi_pos, show 0 ≤ |β| *X^3 by positivity]
    _ = _ := by ring

/-- Splitting θ = a/q + β separates the integer-periodic phase. -/
theorem oscillatingWeight_add_rational {q : ℕ} [NeZero q] (a : ℤ) (X β : ℝ) (n : ℕ) :
    oscillatingWeight X ((a:ℝ)/q+β) n =
      oscillatingWeight X β n * ZMod.stdAddChar ((a : ZMod q)*(n : ZMod q)^3) := by
  have he : (a : ZMod q)*(n : ZMod q)^3 = ((a*(n : ℤ)^3 : ℤ) : ZMod q) := by
    push_cast
    rfl
  rw [he, ZMod.stdAddChar_coe]
  unfold oscillatingWeight
  rw [mul_assoc (smoothCubicWeight X n : ℂ) (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp [hq0]
  ring

/-- The divisor definition of c_d(n) from (16). -/
def divisorRamanujan (d n : ℕ) : ℝ :=
  ∑ f ∈ d.divisors, if f ∣ n then (ArithmeticFunction.moebius (d/f) : ℝ) * f else 0

/-- The weighted cubic exponential sum T after inserting the divisor expression
for the Ramanujan sums, at any (integral) numerator of a major arc. -/
theorem sum_weighted_ramanujan_eq_divisor_expansion (S : Finset ℕ) (b : ℕ → ℝ)
    {q : ℕ} [NeZero q] (a : ℤ) (X β : ℝ) :
    (∑ n ∈ range ⌊X⌋₊, oscillatingWeight X ((a:ℝ)/q+β) (n+1) *
      ((∑ d ∈ S, b d * divisorRamanujan d (n+1) : ℝ) : ℂ)) =
    ∑ d ∈ S, (b d : ℂ)*∑ f ∈ d.divisors,
      (ArithmeticFunction.moebius (d/f) : ℂ)*divisorOscillatingSum X β (a : ZMod q) f := by
  have hshift (n : ℕ) : oscillatingWeight X ((a:ℝ)/q+β) (n+1) =
      oscillatingWeight X β (n+1) * ZMod.stdAddChar ((a:ZMod q)*((n+1:ℕ):ZMod q)^3) := by
    simpa only [Nat.cast_add, Nat.cast_one] using oscillatingWeight_add_rational (q:=q) a X β (n+1)
  simp_rw [hshift, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp_rw [divisorRamanujan, Complex.ofReal_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  simp_rw [divisorOscillatingSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : f ∣ n+1
  · simp [hn]
    ring
  · simp [hn]

/-- Lemma 4.2 with the Ramanujan sums and arithmetic factor both expressed
by the divisor formula (16). Taking S to be the support in (21) gives the
truncated sum T_X of the paper. -/
theorem majorArcApproximation_divisorForm (S : Finset ℕ) (b : ℕ → ℝ)
    (hb : ∀ d ∈ S, 0 ≤ b d) {X : ℝ} (hX : 0 < X) (β : ℝ)
    {q : ℕ} [NeZero q] (a : ℤ) :
    |(∑ n ∈ range ⌊X⌋₊, oscillatingWeight X ((a:ℝ)/q+β) (n+1) *
      ((∑ d ∈ S, b d * divisorRamanujan d (n+1) : ℝ) : ℂ)).re -
      majorArcKernel (β*X^3) * (∑ d ∈ S, b d * ∑ f ∈ d.divisors,
        (ArithmeticFunction.moebius (d/f) : ℝ) * (divisorCubicMean (a : ZMod q) f).re)| ≤
      ((126+108*Real.pi)*(q/X)) * (1+|β| *X^3) *
        (∑ d ∈ S, b d * ∑ f ∈ d.divisors, |(ArithmeticFunction.moebius (d/f) : ℝ)| * f) := by
  rw [sum_weighted_ramanujan_eq_divisor_expansion]
  have h := abs_re_divisor_expansion_sub_kernel S b hX β (a : ZMod q)
  have hb' : (∑ d ∈ S, |b d| * ∑ f ∈ d.divisors, |(ArithmeticFunction.moebius (d/f):ℝ)| *f) =
      ∑ d ∈ S, b d * ∑ f ∈ d.divisors, |(ArithmeticFunction.moebius (d/f):ℝ)| *f := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [abs_of_nonneg (hb d hd)]
  rw [← hb']
  exact h.trans (mul_le_mul_of_nonneg_right (majorArcError_scale hX β q) (by positivity))

theorem divisorRamanujan_eq_ramanujanProduct {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    divisorRamanujan d n = ramanujanProduct d n := by
  rw [ramanujanProduct_eq_divisor_sum hd]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : f ∣ n <;> simp [hf, mul_comm]

/-- Lemma 4.2 at a reduced fraction, and in fact at every rational numerator.
The finite support may be chosen to be the set in (21). The real arithmetic
factor is expressed through the complete sums A_f(a,q), as in the proof. -/
theorem majorArcApproximation (S : Finset ℕ) (hS : ∀ d ∈ S, d ≠ 0)
    {X : ℝ} (hX : 0 < X) (θ : ℝ) {q : ℕ} [NeZero q] (a : ℤ) :
    |(∑ n ∈ range ⌊X⌋₊, oscillatingWeight X θ (n+1) *
      ((∑ d ∈ S, coefficient d * ramanujanProduct d (n+1) : ℝ) : ℂ)).re -
      majorArcKernel ((θ-(a:ℝ)/q)*X^3) * (∑ d ∈ S, coefficient d * ∑ f ∈ d.divisors,
        (ArithmeticFunction.moebius (d/f):ℝ) * (divisorCubicMean (a : ZMod q) f).re)| ≤
      ((126+108*Real.pi)*(q/X)) * (1+|θ-(a:ℝ)/q| *X^3) *
        (∑ d ∈ S, coefficient d * ∑ f ∈ d.divisors, |(ArithmeticFunction.moebius (d/f):ℝ)| *f) := by
  have h := majorArcApproximation_divisorForm (q := q) S coefficient
    (fun d hd => (coefficient_bounds (hS d hd)).1.le) hX (θ-(a:ℝ)/q) a
  rw [show (a:ℝ)/q + (θ - (a:ℝ)/q) = θ by ring] at h
  have hw (n : ℕ) : (∑ d ∈ S, coefficient d * divisorRamanujan d (n+1)) =
      ∑ d ∈ S, coefficient d * ramanujanProduct d (n+1) := by
    exact sum_congr rfl (fun d hd => by rw [divisorRamanujan_eq_ramanujanProduct (hS d hd)])
  simpa only [hw] using h

end
end LottTheorems.Cubes
