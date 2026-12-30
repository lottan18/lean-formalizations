/-
Extracted and reorganized from Andrew Lott’s Lean 4.33.1 adaptation of
Google DeepMind formal-papers (Apache 2.0, license included).
See UPSTREAM.md for the files, sections and changes.
-/
import TwoSquares.Statements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.Divisors

open Finset
namespace Real

/-! ### Distance to the nearest integer and guarded reciprocal cap -/

/-- Distance $\|\beta\| = |\beta - \mathrm{round}(\beta)|$ from $\beta \in \mathbb{R}$ to the
nearest integer. -/
noncomputable def distInt (β : ℝ) : ℝ := |β - round β|

/-- Definitional equality for `Real.distInt`. -/
theorem distInt_def (β : ℝ) : distInt β = |β - round β| := by rfl

/-- The nearest-integer distance at $0$ vanishes. -/
@[simp, grind =] theorem distInt_zero : distInt 0 = 0 := by simp [distInt]

/-- The nearest-integer distance at $1$ vanishes. -/
@[simp, grind =] theorem distInt_one : distInt 1 = 0 := by simp [distInt]

/-- Every integer has nearest-integer distance $0$. -/
@[simp, grind =] theorem distInt_intCast (m : ℤ) : distInt m = 0 := by simp [distInt]

/-- Every natural number has nearest-integer distance $0$. -/
@[simp, grind =] theorem distInt_natCast (n : ℕ) : distInt n = 0 := by simp [distInt]

/-- The nearest-integer distance is nonnegative. -/
theorem distInt_nonneg (β : ℝ) : 0 ≤ distInt β := abs_nonneg _

/-- Every real number lies within $1/2$ of an integer. -/
theorem distInt_le_half (β : ℝ) : distInt β ≤ 1 / 2 := abs_sub_round β

end Real
namespace CircleMethod

/-! ### Standard additive character and trigonometric polynomials -/

/-- The standard $1$-periodic additive character $e(\alpha) = \exp(2\pi i \alpha)$ on
$\mathbb{R}$. -/
noncomputable def stdExp (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * α)

/-- Definitional equality for `CircleMethod.stdExp`. -/
theorem stdExp_def (α : ℝ) : stdExp α = Complex.exp (2 * Real.pi * Complex.I * α) := by rfl

/-- Evaluation $e(0) = 1$ of `CircleMethod.stdExp`. -/
@[simp, grind =] theorem stdExp_zero : stdExp 0 = 1 := by simp [stdExp]

/-- Additivity $e(\alpha + \beta) = e(\alpha)\,e(\beta)$. -/
theorem stdExp_add (α β : ℝ) : stdExp (α + β) = stdExp α * stdExp β := by
  rw [stdExp_def, stdExp_def, stdExp_def, ← Complex.exp_add]; push_cast; ring_nf

/-- Subtraction law $e(\alpha - \beta) = e(\alpha) / e(\beta)$. -/
theorem stdExp_sub (α β : ℝ) : stdExp (α - β) = stdExp α / stdExp β := by
  rw [stdExp_def, stdExp_def, stdExp_def, ← Complex.exp_sub]; push_cast; ring_nf

/-- Inversion law $e(-\alpha) = e(\alpha)^{-1}$. -/
theorem stdExp_neg (α : ℝ) : stdExp (-α) = (stdExp α)⁻¹ := by
  rw [stdExp_def, stdExp_def, ← Complex.exp_neg]; push_cast; ring_nf

/-- Complex conjugation $\overline{e(\alpha)} = e(-\alpha)$. -/
theorem star_stdExp (α : ℝ) : star (stdExp α) = stdExp (-α) := by
  rw [stdExp_def, stdExp_def, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring_nf

/-- Unit modulus $|e(\alpha)| = 1$ of the standard additive character. -/
@[simp, grind =]
theorem norm_stdExp (α : ℝ) : ‖stdExp α‖ = 1 := by
  rw [stdExp_def, show (2 * Real.pi * Complex.I * α : ℂ) =
    ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The standard additive character $e(\alpha)$ is everywhere nonzero. -/
@[simp] theorem stdExp_ne_zero (α : ℝ) : stdExp α ≠ 0 := Complex.exp_ne_zero _

/-- At every integer $m \in \mathbb{Z}$, $e(m) = 1$. -/
@[simp, grind =]
theorem stdExp_intCast (m : ℤ) : stdExp m = 1 := by
  rw [stdExp_def, show (2 * Real.pi * Complex.I * (m : ℝ) : ℂ) =
    m * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- At every natural number $n \in \mathbb{N}$, $e(n) = 1$. -/
@[simp, grind =] theorem stdExp_natCast (n : ℕ) : stdExp n = 1 := by exact_mod_cast stdExp_intCast n

/-- Evaluation $e(1) = 1$ of `CircleMethod.stdExp`. -/
@[simp, grind =] theorem stdExp_one : stdExp 1 = 1 := by simpa using stdExp_natCast 1

/-- Integer-translation invariance $e(\alpha + m) = e(\alpha)$ of `CircleMethod.stdExp`. -/
@[simp, grind =]
theorem stdExp_add_intCast (α : ℝ) (m : ℤ) : stdExp (α + m) = stdExp α := by
  rw [stdExp_add, stdExp_intCast, mul_one]

/-- Integer-subtraction invariance $e(\alpha - m) = e(\alpha)$ of `CircleMethod.stdExp`. -/
@[simp, grind =]
theorem stdExp_sub_intCast (α : ℝ) (m : ℤ) : stdExp (α - m) = stdExp α := by
  rw [stdExp_sub, stdExp_intCast, div_one]

/-- Unit-shift invariance $e(\alpha + 1) = e(\alpha)$ of `CircleMethod.stdExp`. -/
@[simp, grind =]
theorem stdExp_add_one (α : ℝ) : stdExp (α + 1) = stdExp α := by
  simpa using stdExp_add_intCast α 1

/-- The standard additive character $e(\alpha)$ is $1$-periodic. -/
theorem stdExp_periodic : Function.Periodic stdExp 1 := stdExp_add_one

/-- Natural-number multiple law $e(n\alpha) = e(\alpha)^n$. -/
theorem stdExp_nat_mul (n : ℕ) (α : ℝ) : stdExp (n * α) = stdExp α ^ n := by
  rw [stdExp_def, stdExp_def, ← Complex.exp_nat_mul]; push_cast; ring_nf

end CircleMethod
namespace Real

/-- The nearest-integer distance `Real.distInt t` coincides with the quotient norm
`‖(t : UnitAddCircle)‖` on `ℝ / ℤ`. -/
theorem distInt_eq_norm_unitAddCircle (t : ℝ) : distInt t = ‖(t : UnitAddCircle)‖ := by
  rw [distInt_def, UnitAddCircle.norm_eq]

/-- Sharp piecewise upper bound `B(N, t) = min(N, (2 ‖t‖_{ℝ/ℤ})⁻¹)` for a linear exponential sum
of length at most `N`, taking value `N` when `‖(t : UnitAddCircle)‖ = 0`. -/
noncomputable def linearExpBound (N : ℕ) (t : ℝ) : ℝ :=
  if ‖(t : UnitAddCircle)‖ = 0 then (N : ℝ) else min (N : ℝ) (1 / (2 * ‖(t : UnitAddCircle)‖))

/-- Definitional equality for `Real.linearExpBound`. -/
theorem linearExpBound_def (N : ℕ) (t : ℝ) :
    linearExpBound N t =
      if ‖(t : UnitAddCircle)‖ = 0 then (N : ℝ)
      else min (N : ℝ) (1 / (2 * ‖(t : UnitAddCircle)‖)) := rfl

/-- Expression of `Real.linearExpBound` in terms of `Real.distInt`. -/
theorem linearExpBound_eq_of_distInt (N : ℕ) (t : ℝ) :
    linearExpBound N t =
      if distInt t = 0 then (N : ℝ) else min (N : ℝ) (1 / (2 * distInt t)) := by
  rw [linearExpBound_def, distInt_eq_norm_unitAddCircle]

/-- At length `N = 0`, `Real.linearExpBound` vanishes for every `t : ℝ`. -/
@[simp, grind =]
theorem linearExpBound_zero_left (t : ℝ) : linearExpBound 0 t = 0 := by
  rw [linearExpBound_def, Nat.cast_zero]
  split_ifs
  · rfl
  · exact min_eq_left (by positivity)

/-- At `t = 0`, `Real.linearExpBound` equals `N`. -/
@[simp, grind =]
theorem linearExpBound_zero_right (N : ℕ) : linearExpBound N 0 = (N : ℝ) := by
  simp [linearExpBound_def]

/-- `Real.linearExpBound` is nonnegative for all `N : ℕ` and `t : ℝ`. -/
theorem linearExpBound_nonneg (N : ℕ) (t : ℝ) : 0 ≤ linearExpBound N t := by
  rw [linearExpBound_def]
  split_ifs
  · positivity
  · exact le_min (Nat.cast_nonneg N) (by positivity)

/-- `Real.linearExpBound N t` never exceeds `N`. -/
theorem linearExpBound_le (N : ℕ) (t : ℝ) : linearExpBound N t ≤ (N : ℝ) := by
  rw [linearExpBound_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Evaluation of `Real.linearExpBound` when `‖(t : UnitAddCircle)‖ ≠ 0`. -/
theorem linearExpBound_ne_zero (N : ℕ) {t : ℝ} (ht : ‖(t : UnitAddCircle)‖ ≠ 0) :
    linearExpBound N t = min (N : ℝ) (1 / (2 * ‖(t : UnitAddCircle)‖)) := by
  simp only [linearExpBound_def, ht, ↓reduceIte]

end Real
namespace CircleMethod
/-- Triangle-inequality bound on a finite exponential sum of `CircleMethod.stdExp` by the
cardinality of the index set. -/
theorem norm_sum_stdExp_le_card {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ‖∑ j ∈ s, stdExp (g j)‖ ≤ (s.card : ℝ) :=
  (norm_sum_le _ _).trans_eq (by simp)
/-- Lower bound $|e(\beta) - 1| \ge 4\|\beta\|$ by concavity of $\sin(\pi t)$ on $[0, 1/2]$. -/
theorem four_mul_distInt_le_norm_stdExp_sub_one (β : ℝ) :
    4 * Real.distInt β ≤ ‖stdExp β - 1‖ := by
  set δ : ℝ := β - round β
  have hdist : Real.distInt β = |δ| := Real.distInt_def β
  have hδ_half : |δ| ≤ 1 / 2 := hdist ▸ Real.distInt_le_half β
  have hexp : stdExp β = Complex.exp (Complex.I * ((2 * Real.pi * δ : ℝ) : ℂ)) := by
    rw [← stdExp_sub_intCast β (round β), stdExp_def]
    dsimp [δ]
    push_cast
    ring_nf
  rw [hdist, hexp, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * δ) / 2 = Real.pi * δ by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hsin_abs : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * |δ|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    rcases le_or_gt 0 δ with hδ0 | hδ0
    · have h1 : 0 ≤ Real.sin (Real.pi * δ) := by rwa [abs_of_nonneg hδ0] at hsin_nonneg
      rw [abs_of_nonneg hδ0, abs_of_nonneg h1]
    · have h1 : 0 ≤ Real.sin (Real.pi * (-δ)) := by rwa [abs_of_neg hδ0] at hsin_nonneg
      have hneg : Real.sin (Real.pi * δ) = -Real.sin (Real.pi * (-δ)) := by
        rw [← Real.sin_neg]
        ring_nf
      rw [abs_of_neg hδ0, hneg, abs_neg, abs_of_nonneg h1]
  rw [hsin_abs]
  have hmul := Real.mul_le_sin (x := Real.pi * |δ|) (by positivity) (by nlinarith [Real.pi_pos])
  rw [show 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| by field_simp [Real.pi_ne_zero]] at hmul
  linarith

private lemma sum_Ico_int_sub {G : Type*} [AddCommGroup G] (g : ℤ → G) {a b : ℤ} (hab : a ≤ b) :
    (∑ j ∈ Ico a b, (g (j + 1) - g j)) = g b - g a := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b _ ih =>
    have hIco : Ico a (b + 1) = insert b (Ico a b) := by
      ext x
      simp only [mem_Ico, mem_insert]
      omega
    rw [hIco, sum_insert (by simp [mem_Ico]), ih]
    abel

private lemma sum_Ico_stdExp_linear_mul_sub_one {a b : ℤ} (hab : a ≤ b) (β c₀ : ℝ) :
    (∑ j ∈ Ico a b, stdExp (β * (j : ℝ) + c₀)) * (stdExp β - 1) =
      stdExp (β * (b : ℝ) + c₀) - stdExp (β * (a : ℝ) + c₀) := by
  rw [sum_mul]
  have hterm : ∀ j : ℤ, stdExp (β * (j : ℝ) + c₀) * (stdExp β - 1) =
      stdExp (β * ((j + 1 : ℤ) : ℝ) + c₀) - stdExp (β * (j : ℝ) + c₀) := by
    intro j
    rw [mul_sub, mul_one, ← stdExp_add]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  exact sum_Ico_int_sub (fun j : ℤ ↦ stdExp (β * (j : ℝ) + c₀)) hab

private lemma norm_sum_Ico_stdExp_linear_mul_le (a b : ℤ) (β c₀ : ℝ) :
    ‖∑ j ∈ Ico a b, stdExp (β * (j : ℝ) + c₀)‖ * (2 * ‖(β : UnitAddCircle)‖) ≤ 1 := by
  rcases le_or_gt a b with hab | hba
  · have hprod : ‖(∑ j ∈ Ico a b, stdExp (β * (j : ℝ) + c₀)) * (stdExp β - 1)‖ ≤ 2 := by
      rw [sum_Ico_stdExp_linear_mul_sub_one hab β c₀]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_stdExp, norm_stdExp]
      norm_num
    rw [norm_mul] at hprod
    have hlow : 4 * ‖(β : UnitAddCircle)‖ ≤ ‖stdExp β - 1‖ :=
      Real.distInt_eq_norm_unitAddCircle β ▸ four_mul_distInt_le_norm_stdExp_sub_one β
    have hnonneg : 0 ≤ ‖∑ j ∈ Ico a b, stdExp (β * (j : ℝ) + c₀)‖ := norm_nonneg _
    nlinarith
  · rw [Ico_eq_empty (by omega)]
    simp

/-- On any integer interval `Finset.Ico a b` of width `b - a ≤ N`, the linear exponential sum
`∑ j ∈ Ico a b, stdExp (β * j + c₀)` is bounded in norm by `Real.linearExpBound N β`. -/
theorem norm_sum_Ico_stdExp_linear_le_linearExpBound {a b : ℤ} {N : ℕ} (hab : b - a ≤ N)
    (β c₀ : ℝ) :
    ‖∑ j ∈ Ico a b, stdExp (β * (j : ℝ) + c₀)‖ ≤ Real.linearExpBound N β := by
  have hcard : ‖∑ j ∈ Ico a b, stdExp (β * (j : ℝ) + c₀)‖ ≤ (N : ℝ) := by
    refine (norm_sum_stdExp_le_card _ _).trans ?_
    rw [Int.card_Ico]
    exact_mod_cast (by omega : (b - a).toNat ≤ N)
  rw [Real.linearExpBound_def]
  split_ifs with h0
  · exact hcard
  · refine le_min hcard ?_
    have hpos : 0 < 2 * ‖(β : UnitAddCircle)‖ :=
      mul_pos zero_lt_two (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    rw [le_div_iff₀ hpos]
    exact norm_sum_Ico_stdExp_linear_mul_le a b β c₀

end CircleMethod
section ReciprocalFractionalPartSum

open Finset

namespace PaperLib.Real

private lemma sum_Ico_inv_le_one_add_log (q : ℕ) :
    (∑ k ∈ Ico 1 (q + 1), (1 / (k : ℝ))) ≤ 1 + Real.log (q : ℝ) := by
  have h : (∑ k ∈ Ico 1 (q + 1), (1 / (k : ℝ))) = (harmonic q : ℝ) := by
    rw [harmonic_eq_sum_Icc, Finset.Ico_add_one_right_eq_Icc]
    simp only [one_div, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact h.trans_le (harmonic_le_one_add_log q)

private noncomputable def centeredResidue (α : ℝ) (p : ℤ) (q a j : ℕ) : ℕ :=
  ((round ((q : ℝ) * ((a : ℝ) * α + ((q : ℝ) - 1) / 2 * (α - (p : ℝ) / (q : ℝ)))) +
    (j : ℤ) * p) % (q : ℤ)).toNat

private lemma centeredResidue_apply (α : ℝ) (p : ℤ) (q a j : ℕ) :
    centeredResidue α p q a j =
      ((round ((q : ℝ) * ((a : ℝ) * α + ((q : ℝ) - 1) / 2 * (α - (p : ℝ) / (q : ℝ)))) +
        (j : ℤ) * p) % (q : ℤ)).toNat :=
  rfl

private lemma centeredResidue_mem_range {α : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (a j : ℕ) :
    centeredResidue α p q a j ∈ range q := by
  rw [centeredResidue_apply]
  have hq0 : (0 : ℤ) < q := by omega
  have hlt := Int.emod_lt_of_pos (round ((q : ℝ) * ((a : ℝ) * α + ((q : ℝ) - 1) / 2 *
    (α - (p : ℝ) / (q : ℝ)))) + (j : ℤ) * p) hq0
  exact mem_range.mpr ((Int.toNat_lt (Int.emod_nonneg _ hq0.ne')).mpr hlt)

private lemma injOn_centeredResidue (α : ℝ) {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (a : ℕ) :
    Set.InjOn (centeredResidue α p q a) (range q : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [mem_coe, mem_range] at hj₁ hj₂
  let k₀ : ℤ := round ((q : ℝ) * ((a : ℝ) * α + ((q : ℝ) - 1) / 2 * (α - (p : ℝ) / (q : ℝ))))
  have hq0 : (0 : ℤ) < q := by omega
  have hmod : (k₀ + (j₁ : ℤ) * p) % (q : ℤ) = (k₀ + (j₂ : ℤ) * p) % (q : ℤ) := by
    have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (k₀ + (j₁ : ℤ) * p) hq0.ne')
    have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (k₀ + (j₂ : ℤ) * p) hq0.ne')
    have heq' : ((k₀ + (j₁ : ℤ) * p) % (q : ℤ)).toNat =
        ((k₀ + (j₂ : ℤ) * p) % (q : ℤ)).toNat := by
      simpa only [centeredResidue_apply, k₀] using heq
    omega
  have hdvd_z : (q : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * p := by
    have hsub := Int.ModEq.dvd (Int.ModEq.symm hmod)
    rwa [show (k₀ + (j₁ : ℤ) * p) - (k₀ + (j₂ : ℤ) * p) = ((j₁ : ℤ) - (j₂ : ℤ)) * p by ring]
      at hsub
  have hdvd_diff : q ∣ ((j₁ : ℤ) - (j₂ : ℤ)).natAbs :=
    hcop.symm.dvd_of_dvd_mul_right (by rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hdvd_z)
  rcases Nat.eq_zero_or_pos ((j₁ : ℤ) - (j₂ : ℤ)).natAbs with h0 | hpos
  · omega
  · have := Nat.le_of_dvd hpos hdvd_diff
    omega

private noncomputable def residueExpWeight (N q u : ℕ) : ℝ :=
  if min u (q - u) ≤ 1 then (N : ℝ) else (q : ℝ) / (2 * ((min u (q - u) - 1 : ℕ) : ℝ))

private lemma residueExpWeight_apply (N q u : ℕ) :
    residueExpWeight N q u =
      if min u (q - u) ≤ 1 then (N : ℝ) else (q : ℝ) / (2 * ((min u (q - u) - 1 : ℕ) : ℝ)) :=
  rfl

private lemma residueExpWeight_nonneg (N q u : ℕ) : 0 ≤ residueExpWeight N q u := by
  rw [residueExpWeight_apply]
  split_ifs <;> positivity

private lemma min_mod_le_natAbs_sub_mul (z k : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    min (z % (q : ℤ)).toNat (q - (z % (q : ℤ)).toNat) ≤ (z - (q : ℤ) * k).natAbs := by
  have hq0 : (0 : ℤ) < q := by omega
  have hdiv := Int.mul_ediv_add_emod z (q : ℤ)
  have hnn := Int.emod_nonneg z hq0.ne'
  have hlt := Int.emod_lt_of_pos z hq0
  let m : ℤ := z / (q : ℤ) - k
  rw [show z - (q : ℤ) * k = (q : ℤ) * m + z % (q : ℤ) by dsimp [m]; linarith]
  rcases le_or_gt 0 m with hm | hm
  · have : z % (q : ℤ) ≤ (q : ℤ) * m + z % (q : ℤ) := by nlinarith
    omega
  · have : (q : ℤ) * m + z % (q : ℤ) ≤ z % (q : ℤ) - (q : ℤ) := by nlinarith
    omega

private lemma sub_one_le_mul_norm_add {α : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hap : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) (a : ℕ) {j : ℕ} (hj : j < q) :
    ((min (centeredResidue α p q a j) (q - centeredResidue α p q a j) : ℕ) : ℝ) - 1 ≤
      (q : ℝ) * ‖(((a + j : ℕ) : ℝ) * α : UnitAddCircle)‖ := by
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let c : ℝ := (a : ℝ) * α + ((q : ℝ) - 1) / 2 * (α - (p : ℝ) / (q : ℝ))
  let k₀ : ℤ := round ((q : ℝ) * c)
  let z : ℤ := k₀ + (j : ℤ) * p
  let k : ℤ := round (((a + j : ℕ) : ℝ) * α)
  have herr : |(q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (z : ℝ)| ≤ 1 := by
    have hdecomp : (q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (z : ℝ) = ((q : ℝ) * c - (k₀ : ℝ)) +
        (q : ℝ) * ((j : ℝ) - ((q : ℝ) - 1) / 2) * (α - (p : ℝ) / (q : ℝ)) := by
      dsimp [c, z]
      push_cast
      field_simp
      ring
    have h1 : |(q : ℝ) * c - (k₀ : ℝ)| ≤ 1 / 2 := abs_sub_round ((q : ℝ) * c)
    have hj_abs : |(j : ℝ) - ((q : ℝ) - 1) / 2| ≤ (q : ℝ) / 2 := by
      rw [abs_le]
      have hjq : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : |(q : ℝ) * ((j : ℝ) - ((q : ℝ) - 1) / 2) * (α - (p : ℝ) / (q : ℝ))| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hqp]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hj_abs hqp.le) hap (abs_nonneg _)
        (by positivity)).trans_eq (by field_simp)
    rw [hdecomp]
    exact (abs_add_le _ _).trans (by linarith)
  have hmin : ((min (centeredResidue α p q a j) (q - centeredResidue α p q a j) : ℕ) : ℝ) ≤
      |(z : ℝ) - (q : ℝ) * (k : ℝ)| := by
    have hnat : ((min (centeredResidue α p q a j) (q - centeredResidue α p q a j) : ℕ) : ℝ) ≤
        ((z - (q : ℤ) * k).natAbs : ℝ) := by
      rw [centeredResidue_apply]
      exact Nat.cast_le.mpr (min_mod_le_natAbs_sub_mul z k hq)
    exact hnat.trans_eq (by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast])
  rw [UnitAddCircle.norm_eq]
  have hmul : (q : ℝ) * |((a + j : ℕ) : ℝ) * α - (k : ℝ)| =
      |(q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (q : ℝ) * (k : ℝ)| := by
    calc
      (q : ℝ) * |((a + j : ℕ) : ℝ) * α - (k : ℝ)| =
          |(q : ℝ)| * |((a + j : ℕ) : ℝ) * α - (k : ℝ)| := by rw [abs_of_pos hqp]
      _ = |(q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (q : ℝ) * (k : ℝ)| := by
          rw [← abs_mul]
          congr 1
          ring
  have htri : |(z : ℝ) - (q : ℝ) * (k : ℝ)| ≤ |(q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (z : ℝ)| +
      |(q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (q : ℝ) * (k : ℝ)| := by
    rw [show (z : ℝ) - (q : ℝ) * (k : ℝ) = -((q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (z : ℝ)) +
      ((q : ℝ) * (((a + j : ℕ) : ℝ) * α) - (q : ℝ) * (k : ℝ)) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  linarith

private lemma linearExpBound_le_residueExpWeight {α : ℝ} {p : ℤ} {q N : ℕ} (hq : 1 ≤ q)
    (hap : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) (a : ℕ) {j : ℕ} (hj : j < q) :
    Real.linearExpBound N (((a + j : ℕ) : ℝ) * α) ≤
      residueExpWeight N q (centeredResidue α p q a j) := by
  rw [residueExpWeight_apply]
  split_ifs with hle
  · exact Real.linearExpBound_le N _
  · have hlow := sub_one_le_mul_norm_add hq hap a hj
    have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hm1 : ((min (centeredResidue α p q a j) (q - centeredResidue α p q a j) - 1 : ℕ) : ℝ) =
        ((min (centeredResidue α p q a j) (q - centeredResidue α p q a j) : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hm_pos : (0 : ℝ) < (min (centeredResidue α p q a j)
        (q - centeredResidue α p q a j) - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlow' : ((min (centeredResidue α p q a j)
        (q - centeredResidue α p q a j) - 1 : ℕ) : ℝ) ≤
        (q : ℝ) * ‖(((a + j : ℕ) : ℝ) * α : UnitAddCircle)‖ := by rwa [hm1]
    have hnorm_pos : 0 < ‖(((a + j : ℕ) : ℝ) * α : UnitAddCircle)‖ :=
      pos_of_mul_pos_right (hm_pos.trans_le hlow') hqp.le
    rw [Real.linearExpBound_ne_zero N hnorm_pos.ne']
    exact (min_le_right _ _).trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by linarith))

private lemma sum_filter_half_le_harmonic {q : ℕ} (P : ℕ → Prop) [DecidablePred P] (φ : ℕ → ℕ)
    (hinj : Set.InjOn φ ↑((range q).filter P))
    (hmem : ∀ u ∈ (range q).filter P, φ u ∈ Ico 1 (q + 1)) :
    (∑ u ∈ (range q).filter P, (q : ℝ) / (2 * (φ u : ℝ))) ≤
      ((q : ℝ) / 2) * ∑ k ∈ Ico 1 (q + 1), (1 / (k : ℝ)) := by
  have hsub : ((range q).filter P).image φ ⊆ Ico 1 (q + 1) := by
    intro k hk
    rcases mem_image.mp hk with ⟨u, hu, rfl⟩
    exact hmem u hu
  calc
    (∑ u ∈ (range q).filter P, (q : ℝ) / (2 * (φ u : ℝ))) =
        ∑ k ∈ ((range q).filter P).image φ, (q : ℝ) / (2 * (k : ℝ)) :=
      (sum_image (f := fun k : ℕ ↦ (q : ℝ) / (2 * (k : ℝ))) hinj).symm
    _ ≤ ∑ k ∈ Ico 1 (q + 1), (q : ℝ) / (2 * (k : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ((q : ℝ) / 2) * ∑ k ∈ Ico 1 (q + 1), (1 / (k : ℝ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring

private lemma sum_range_residueExpWeight_le (N q : ℕ) :
    (∑ u ∈ range q, residueExpWeight N q u) ≤
      3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  rw [← sum_filter_add_sum_filter_not (range q) (fun u ↦ min u (q - u) ≤ 1)]
  have hsmall : (∑ u ∈ (range q).filter (fun u ↦ min u (q - u) ≤ 1), residueExpWeight N q u) ≤
      3 * (N : ℝ) := by
    have hsub : (range q).filter (fun u ↦ min u (q - u) ≤ 1) ⊆ ({0, 1, q - 1} : Finset ℕ) := by
      intro u hu
      rw [mem_filter, mem_range] at hu
      simp only [mem_insert, mem_singleton]
      omega
    have hcard : #((range q).filter (fun u ↦ min u (q - u) ≤ 1)) ≤ 3 :=
      (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp))))
    have heq : (∑ u ∈ (range q).filter (fun u ↦ min u (q - u) ≤ 1), residueExpWeight N q u) =
        ∑ _ ∈ (range q).filter (fun u ↦ min u (q - u) ≤ 1), (N : ℝ) :=
      sum_congr rfl fun u hu ↦ by
        simp only [residueExpWeight_apply, (mem_filter.mp hu).2, ↓reduceIte]
    rw [heq, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg N)
  let S := (range q).filter (fun u ↦ ¬ min u (q - u) ≤ 1)
  rw [← sum_filter_add_sum_filter_not S (fun u ↦ 2 * u ≤ q)]
  have hleft : (∑ u ∈ S.filter (fun u ↦ 2 * u ≤ q), residueExpWeight N q u) ≤
      ((q : ℝ) / 2) * ∑ k ∈ Ico 1 (q + 1), (1 / (k : ℝ)) := by
    have heq : (∑ u ∈ S.filter (fun u ↦ 2 * u ≤ q), residueExpWeight N q u) =
        ∑ u ∈ (range q).filter (fun u ↦ ¬ min u (q - u) ≤ 1 ∧ 2 * u ≤ q),
          (q : ℝ) / (2 * ((u - 1 : ℕ) : ℝ)) := by
      rw [filter_filter]
      refine sum_congr rfl fun u hu ↦ ?_
      rw [mem_filter] at hu
      simp only [residueExpWeight_apply, hu.2.1, ↓reduceIte]
      rw [Nat.min_eq_left (by omega)]
    rw [heq]
    refine sum_filter_half_le_harmonic _ (fun u ↦ u - 1)
      (fun u₁ hu₁ u₂ hu₂ (h : u₁ - 1 = u₂ - 1) ↦ by
        simp only [mem_coe, mem_filter] at hu₁ hu₂
        omega)
      (fun u hu ↦ by
        simp only [mem_filter, mem_range, mem_Ico] at hu ⊢
        omega)
  have hright : (∑ u ∈ S.filter (fun u ↦ ¬ 2 * u ≤ q), residueExpWeight N q u) ≤
      ((q : ℝ) / 2) * ∑ k ∈ Ico 1 (q + 1), (1 / (k : ℝ)) := by
    have heq : (∑ u ∈ S.filter (fun u ↦ ¬ 2 * u ≤ q), residueExpWeight N q u) =
        ∑ u ∈ (range q).filter (fun u ↦ ¬ min u (q - u) ≤ 1 ∧ ¬ 2 * u ≤ q),
          (q : ℝ) / (2 * ((q - u - 1 : ℕ) : ℝ)) := by
      rw [filter_filter]
      refine sum_congr rfl fun u hu ↦ ?_
      rw [mem_filter] at hu
      simp only [residueExpWeight_apply, hu.2.1, ↓reduceIte]
      rw [Nat.min_eq_right (by omega)]
    rw [heq]
    refine sum_filter_half_le_harmonic _ (fun u ↦ q - u - 1)
      (fun u₁ hu₁ u₂ hu₂ (h : q - u₁ - 1 = q - u₂ - 1) ↦ by
        simp only [mem_coe, mem_filter, mem_range] at hu₁ hu₂
        omega)
      (fun u hu ↦ by
        simp only [mem_filter, mem_range, mem_Ico] at hu ⊢
        omega)
  have hharm := mul_le_mul_of_nonneg_left (sum_Ico_inv_le_one_add_log q) (Nat.cast_nonneg q)
  linarith

/-- Block reciprocal fractional-part sum bound: if $\alpha \in \mathbb{R}$, $p \in \mathbb{Z}$,
and $q \ge 1$ satisfy $\gcd(|p|, q) = 1$ and $|\alpha - p / q| \le 1 / q^2$, then on every block
$[a, a + q)$ of $q$ consecutive natural numbers,
$\sum_{m=a}^{a+q-1} B(N, m \alpha) \le 3 N + q (1 + \log q)$. -/
theorem sum_Ico_linearExpBound_le {α : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (hap : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (a N : ℕ) :
    (∑ m ∈ Ico a (a + q), Real.linearExpBound N ((m : ℝ) * α)) ≤
      3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hshift : (∑ m ∈ Ico a (a + q), Real.linearExpBound N ((m : ℝ) * α)) =
      ∑ j ∈ range q, Real.linearExpBound N (((a + j : ℕ) : ℝ) * α) := by
    have h := Finset.sum_Ico_add (fun m : ℕ ↦ Real.linearExpBound N ((m : ℝ) * α)) 0 q a
    rwa [Nat.zero_add, add_comm q a, Nat.Ico_zero_eq_range, eq_comm] at h
  rw [hshift]
  have hsub : (range q).image (centeredResidue α p q a) ⊆ range q := by
    intro u hu
    rcases mem_image.mp hu with ⟨j, _, rfl⟩
    exact centeredResidue_mem_range hq a j
  calc
    (∑ j ∈ range q, Real.linearExpBound N (((a + j : ℕ) : ℝ) * α)) ≤
        ∑ j ∈ range q, residueExpWeight N q (centeredResidue α p q a j) :=
      sum_le_sum fun j hj ↦ linearExpBound_le_residueExpWeight hq hap a (mem_range.mp hj)
    _ = ∑ u ∈ (range q).image (centeredResidue α p q a), residueExpWeight N q u :=
        (sum_image (injOn_centeredResidue α hq hcop a)).symm
    _ ≤ ∑ u ∈ range q, residueExpWeight N q u :=
        sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ residueExpWeight_nonneg N q u
    _ ≤ 3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ)) := sum_range_residueExpWeight_le N q

/-- Reciprocal fractional-part sum bound over $[1, M]$: if $\alpha \in \mathbb{R}$,
$p \in \mathbb{Z}$, and $q \ge 1$ satisfy $\gcd(|p|, q) = 1$ and $|\alpha - p / q| \le 1 / q^2$,
then for all $M, N \in \mathbb{N}$,
$\sum_{m=1}^M B(N, m \alpha) \le (M / q + 1) (3 N + q (1 + \log q))$. -/
theorem sum_Icc_linearExpBound_le {α : ℝ} {p : ℤ} {q M N : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (hap : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ m ∈ Icc 1 M, Real.linearExpBound N ((m : ℝ) * α)) ≤
      ((M : ℝ) / (q : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hrange : ∀ K : ℕ, (∑ b ∈ range K, ∑ m ∈ Ico (b * q + 1) (b * q + 1 + q),
      Real.linearExpBound N ((m : ℝ) * α)) =
      ∑ m ∈ Ico 1 (K * q + 1), Real.linearExpBound N ((m : ℝ) * α) := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih, Nat.succ_mul, show K * q + q + 1 = K * q + 1 + q by omega]
      exact sum_Ico_consecutive _ (by omega) (by omega)
  have hsub : Icc 1 M ⊆ Ico 1 ((M / q + 1) * q + 1) := fun m hm ↦ by
    rw [mem_Icc] at hm
    rw [mem_Ico]
    have hlt : M < (M / q + 1) * q := by rw [mul_comm]; exact Nat.lt_mul_div_succ M hq
    omega
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hdiv : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast Nat.div_mul_le_self M q)
  calc
    (∑ m ∈ Icc 1 M, Real.linearExpBound N ((m : ℝ) * α)) ≤
        ∑ m ∈ Ico 1 ((M / q + 1) * q + 1), Real.linearExpBound N ((m : ℝ) * α) :=
      sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ Real.linearExpBound_nonneg N _
    _ = ∑ b ∈ range (M / q + 1), ∑ m ∈ Ico (b * q + 1) (b * q + 1 + q),
          Real.linearExpBound N ((m : ℝ) * α) := (hrange (M / q + 1)).symm
    _ ≤ ∑ _ ∈ range (M / q + 1), (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        sum_le_sum fun b _ ↦ sum_Ico_linearExpBound_le hq hcop hap (b * q + 1) N
    _ = (((M / q : ℕ) : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ((M : ℝ) / (q : ℝ) + 1) * (3 * (N : ℝ) + (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end PaperLib.Real

end ReciprocalFractionalPartSum

namespace Nat
/-- Explicit constant
$C_\varepsilon := (2^\varepsilon / (2^\varepsilon - 1))^{\lfloor 2^{1/\varepsilon} \rfloor_+ + 1}$
in the sub-polynomial divisor bound $\tau(n) \le C_\varepsilon n^\varepsilon$. -/
noncomputable def divisorRpowBoundConst (ε : ℝ) : ℝ :=
  ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1)

/-- Explicit closed-form definition of `Nat.divisorRpowBoundConst`. -/
lemma divisorRpowBoundConst_def (ε : ℝ) :
    divisorRpowBoundConst ε =
      ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) :=
  rfl

/-- For every $\varepsilon > 0$, `Nat.divisorRpowBoundConst` at $\varepsilon$ is strictly
positive. -/
lemma divisorRpowBoundConst_pos {ε : ℝ} (hε : 0 < ε) :
    0 < divisorRpowBoundConst ε := by
  rw [divisorRpowBoundConst_def]
  have hb : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hsub : 0 < (2 : ℝ) ^ ε - 1 := _root_.sub_pos.mpr hb
  positivity

/-- Prime-factor local inequality for the explicit sub-polynomial divisor bound, isolating a
constant factor only at primes strictly below the cutoff $P$. -/
private lemma prime_factor_divisor_count_le_explicit {ε : ℝ} (hε : 0 < ε) {P : ℕ}
    (hP : ∀ p : ℕ, P ≤ p → 2 ≤ (p : ℝ) ^ ε) {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (n.factorization p + 1 : ℝ) ≤
      (if p < P then (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1) else 1) *
        ((p : ℝ) ^ ε) ^ n.factorization p := by
  let b : ℝ := (2 : ℝ) ^ ε
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hε
  split_ifs with h
  · have he := one_add_mul_le_pow (a := b - 1) (by linarith : -2 ≤ b - 1)
      (n.factorization p)
    rw [add_sub_cancel] at he
    have hpow : 1 ≤ b ^ n.factorization p := one_le_pow₀ hb.le
    have hmul : (n.factorization p + 1 : ℝ) * (b - 1) ≤ b * b ^ n.factorization p := by
      nlinarith
    calc
      (n.factorization p + 1 : ℝ) ≤ b / (b - 1) * b ^ n.factorization p := by
        simpa only [div_mul_eq_mul_div] using (le_div_iff₀ (_root_.sub_pos.mpr hb)).mpr hmul
      _ ≤ b / (b - 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
        gcongr
        exact Real.rpow_le_rpow (by norm_num)
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le) hε.le
  · rw [one_mul]
    have htwo := hP p (by omega)
    have he : n.factorization p + 1 ≤ 2 ^ n.factorization p := Nat.lt_two_pow_self
    exact (by exact_mod_cast he : (n.factorization p + 1 : ℝ) ≤
      (2 : ℝ) ^ n.factorization p).trans (pow_le_pow_left₀ (by norm_num) htwo _)

/-- Explicit sub-polynomial bound on the divisor-counting function (strengthening
`TauCeti.exists_pos_card_divisors_le_rpow` with an explicit closed-form constant): for every
$\varepsilon > 0$ and every $n \in \mathbb{N}$ (including $n = 0$),
$\tau(n) \le C_\varepsilon n^\varepsilon$. -/
theorem card_divisors_le_divisorRpowBoundConst_mul_rpow {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (n.divisors.card : ℝ) ≤ divisorRpowBoundConst ε * (n : ℝ) ^ ε := by
  let P : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1
  have hP : ∀ p : ℕ, P ≤ p → 2 ≤ (p : ℝ) ^ ε := by
    intro p hp
    have hgt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hp)
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ (p : ℝ) ^ ε :=
        Real.rpow_le_rpow (by positivity) hgt.le hε.le
  let A : ℝ := (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)
  have hb : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hA : 1 ≤ A := (le_div_iff₀ (_root_.sub_pos.mpr hb)).mpr (by linarith)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hε.ne']
  have hprod : (∏ p ∈ n.primeFactors, (if p < P then A else 1)) ≤ A ^ P := by
    rw [← Finset.prod_filter]
    simpa using Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun _ _ ↦ hA.trans' zero_le_one) (fun _ _ _ ↦ hA)
  have hfactor : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm ε,
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    norm_cast
    rw [← Nat.prod_primeFactors_pow_factorization hn]
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) := by
    rw [Nat.card_divisors hn, Nat.cast_prod]
    simp
  rw [divisorRpowBoundConst_def]
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) := hcard
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < P then A else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod (fun _ _ ↦ by positivity)
        (fun _ hp ↦ prime_factor_divisor_count_le_explicit hε hP hp)
    _ = (∏ p ∈ n.primeFactors, (if p < P then A else 1)) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hfactor]
    _ ≤ A ^ P * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hprod (by positivity)

end Nat
