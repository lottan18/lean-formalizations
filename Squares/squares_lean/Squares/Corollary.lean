import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
# The finite van der Corput implication (Appendix A)

This module proves the finite Fourier orthogonality and correlation calculations,
and deduces a cardinality bound from a nonnegative normalized witness. All
coefficients in the witness are real and may have either sign.
-/

open scoped BigOperators ComplexConjugate
open Finset

namespace Squares.Corollary

variable {M : ℕ} [NeZero M]

/-- The unnormalized positive-sign Fourier transform of a finite set. -/
noncomputable def setFourier (A : Finset (ZMod M)) (ξ : ZMod M) : ℂ :=
  ∑ a ∈ A, ZMod.stdAddChar (a * ξ)

/-- The nonnegative Fourier energy of a set. -/
noncomputable def energy (A : Finset (ZMod M)) (ξ : ZMod M) : ℝ :=
  Complex.normSq (setFourier A ξ)

lemma energy_nonneg (A : Finset (ZMod M)) (ξ : ZMod M) : 0 ≤ energy A ξ :=
  Complex.normSq_nonneg _

lemma setFourier_zero (A : Finset (ZMod M)) : setFourier A 0 = A.card := by
  simp [setFourier]

lemma energy_zero (A : Finset (ZMod M)) : energy A 0 = (A.card : ℝ) ^ 2 := by
  simp [energy, setFourier_zero, Complex.normSq_apply, pow_two]

/-- Orthogonality, with no analytic or Fourier-identity hypothesis. -/
lemma character_orthogonality (t : ZMod M) :
    ∑ ξ : ZMod M, ZMod.stdAddChar (t * ξ) = if t = 0 then (M : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M h)

lemma energy_expansion (A : Finset (ZMod M)) (ξ : ZMod M) :
    (energy A ξ : ℂ) =
      ∑ a ∈ A, ∑ b ∈ A, ZMod.stdAddChar ((a - b) * ξ) := by
  rw [energy, Complex.normSq_eq_conj_mul_self]
  rw [mul_comm]
  simp only [setFourier, map_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Fourier correlation with a character, as an exact finite sum. -/
lemma correlation_identity (A : Finset (ZMod M)) (d : ZMod M) :
    ∑ ξ : ZMod M, (energy A ξ : ℂ) * ZMod.stdAddChar (d * ξ) =
      ∑ a ∈ A, ∑ b ∈ A, if a - b + d = 0 then (M : ℂ) else 0 := by
  simp_rw [energy_expansion, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  simp_rw [← AddChar.map_add_eq_mul, ← add_mul]
  exact character_orthogonality _

/-- Parseval for an indicator, without a pre-existing Parseval assumption. -/
lemma energy_sum (A : Finset (ZMod M)) :
    ∑ ξ : ZMod M, energy A ξ = (M : ℝ) * A.card := by
  have h := correlation_identity A 0
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, add_zero,
    sub_eq_zero] at h
  have hh : ∑ ξ : ZMod M, (energy A ξ : ℂ) = (M : ℂ) * A.card := by
    simpa [Finset.sum_ite_eq', mul_comm] using h
  simpa using congrArg Complex.re hh

/-- A forbidden difference annihilates its Fourier correlation. -/
lemma forbidden_correlation (A : Finset (ZMod M)) (d : ZMod M)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a - b + d ≠ 0) :
    ∑ ξ : ZMod M, energy A ξ * (ZMod.stdAddChar (d * ξ)).re = 0 := by
  have h := correlation_identity A d
  have hz : (∑ a ∈ A, ∑ b ∈ A,
      if a - b + d = 0 then (M : ℂ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    simp [hd a ha b hb]
  rw [hz] at h
  have hr := congrArg Complex.re h
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] using hr

/-- The Fourier identity for a real cosine witness. -/
lemma witness_correlation {ι : Type*} [DecidableEq ι]
    (A : Finset (ZMod M)) (D : Finset ι) (freq : ι → ZMod M)
    (a₀ : ℝ) (c : ι → ℝ)
    (hd : ∀ d ∈ D, ∀ a ∈ A, ∀ b ∈ A, a - b + freq d ≠ 0) :
    ∑ ξ : ZMod M, energy A ξ *
        (a₀ + ∑ d ∈ D, c d * (ZMod.stdAddChar (freq d * ξ)).re) =
      a₀ * M * A.card := by
  simp_rw [mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  have hc : (∑ ξ : ZMod M, ∑ d ∈ D,
      energy A ξ * (c d * (ZMod.stdAddChar (freq d * ξ)).re)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro d hdD
    simp_rw [show ∀ ξ : ZMod M,
      energy A ξ * (c d * (ZMod.stdAddChar (freq d * ξ)).re) =
        c d * (energy A ξ * (ZMod.stdAddChar (freq d * ξ)).re) by intro ξ; ring]
    rw [← Finset.mul_sum, forbidden_correlation A (freq d) (hd d hdD), mul_zero]
  rw [hc, add_zero, ← Finset.sum_mul, energy_sum]
  ring

/-- Appendix A's cardinality bound, for arbitrary forbidden differences.
The witness is sampled on the cyclic group, and can have signed coefficients. -/
theorem cardinality_le_of_witness {ι : Type*} [DecidableEq ι]
    (A : Finset (ZMod M)) (D : Finset ι) (freq : ι → ZMod M)
    (a₀ : ℝ) (c : ι → ℝ)
    (ha₀ : 0 ≤ a₀)
    (hd : ∀ d ∈ D, ∀ a ∈ A, ∀ b ∈ A, a - b + freq d ≠ 0)
    (hpos : ∀ ξ : ZMod M,
      0 ≤ a₀ + ∑ d ∈ D, c d * (ZMod.stdAddChar (freq d * ξ)).re)
    (hnorm : a₀ + ∑ d ∈ D, c d = 1) :
    (A.card : ℝ) ≤ a₀ * M := by
  have hcorr := witness_correlation A D freq a₀ c hd
  have hterm : (A.card : ℝ) ^ 2 ≤
      ∑ ξ : ZMod M, energy A ξ *
        (a₀ + ∑ d ∈ D, c d * (ZMod.stdAddChar (freq d * ξ)).re) := by
    have hh := Finset.single_le_sum
      (fun ξ (_ : ξ ∈ (Finset.univ : Finset (ZMod M))) =>
        mul_nonneg (energy_nonneg A ξ) (hpos ξ))
      (Finset.mem_univ (0 : ZMod M))
    simpa [energy_zero, hnorm] using hh
  rw [hcorr] at hterm
  by_cases hA : A.card = 0
  · simp only [hA, Nat.cast_zero]
    exact mul_nonneg ha₀ (Nat.cast_nonneg _)
  · have hcard : (0 : ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero hA
    nlinarith


/-- The real part of the standard character is the usual sampled cosine. -/
lemma square_character_re (n : ℕ) (ξ : ZMod M) :
    (ZMod.stdAddChar ((n : ZMod M) ^ 2 * ξ)).re =
      Real.cos (2 * Real.pi * (n : ℝ) ^ 2 * ξ.val / M) := by
  have hcast : ((n ^ 2 * ξ.val : ℕ) : ZMod M) = (n : ZMod M) ^ 2 * ξ := by
    simp
  rw [← hcast]
  push_cast
  have hc := ZMod.stdAddChar_coe (N := M) (n ^ 2 * ξ.val : ℤ)
  push_cast at hc
  rw [hc]
  have heq : (2 * Real.pi * Complex.I * ((n : ℂ) ^ 2 * ξ.val) / M : ℂ) =
      ((2 * Real.pi * (n : ℝ) ^ 2 * ξ.val / M : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.exp_ofReal_mul_I_re]

omit [NeZero M] in
/-- Natural numbers in the range below the modulus embed injectively. -/
lemma cast_eq_of_lt {x y : ℕ} (hx : x < M) (hy : y < M)
    (h : (x : ZMod M) = (y : ZMod M)) : x = y := by
  have hh := congrArg ZMod.val h
  simpa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using hh

/-- The no-wrap step in Appendix A, with the precise modulus `2N+1`. -/
lemma no_wrap {N a b d : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hd : d ≤ N)
    (h : (a : ZMod (2 * N + 1)) - b + d = 0) : a + d = b := by
  have heq : ((a + d : ℕ) : ZMod (2 * N + 1)) = (b : ZMod (2 * N + 1)) := by
    push_cast
    linear_combination h
  exact cast_eq_of_lt (by omega) (by omega) heq

/-- The full finite implication used in Appendix A. A nonnegative normalized
square-frequency cosine polynomial bounds every square-difference-free set.
There is no Fourier identity, asymptotic assertion, or unproved result among
the hypotheses. The existence of the polynomial is the separate upper-bound
construction in the main text. -/
theorem square_free_cardinality_bound (N : ℕ) (A S : Finset ℕ)
    (a₀ : ℝ) (c : ℕ → ℝ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ^ 2 ≤ N)
    (hfree : ∀ a ∈ A, ∀ b ∈ A, ∀ n ∈ S, a + n ^ 2 ≠ b)
    (ha₀ : 0 ≤ a₀)
    (hpos : ∀ θ : ℝ, 0 ≤ a₀ + ∑ n ∈ S,
      c n * Real.cos (2 * Real.pi * (n : ℝ) ^ 2 * θ))
    (hnorm : a₀ + ∑ n ∈ S, c n = 1) :
    (A.card : ℝ) ≤ a₀ * (2 * N + 1) := by
  let M := 2 * N + 1
  haveI : NeZero M := ⟨by omega⟩
  let B : Finset (ZMod M) := A.image (fun (a : ℕ) => (a : ZMod M))
  have hcard : B.card = A.card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb hab
    exact cast_eq_of_lt (by dsimp [M]; have := (hA a ha).2; omega)
      (by dsimp [M]; have := (hA b hb).2; omega) hab
  have hforbid : ∀ n ∈ S, ∀ a ∈ B, ∀ b ∈ B,
      a - b + (n : ZMod M) ^ 2 ≠ 0 := by
    intro n hn a ha b hb hzero
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    apply hfree a' ha' b' hb' n hn
    apply no_wrap (hA a' ha').2 (hA b' hb').2 (hS n hn).2
    simpa only [Nat.cast_pow] using hzero
  have hp : ∀ ξ : ZMod M, 0 ≤ a₀ + ∑ n ∈ S,
      c n * (ZMod.stdAddChar ((n : ZMod M) ^ 2 * ξ)).re := by
    intro ξ
    simpa only [square_character_re, mul_div_assoc] using hpos (ξ.val / M)
  have hh := cardinality_le_of_witness B S (fun n => (n : ZMod M) ^ 2)
    a₀ c ha₀ hforbid hp hnorm
  rw [hcard] at hh
  simpa [M] using hh


/-- The same implication with precisely the manuscript's frequency range
`1 ≤ n ≤ floor(sqrt N)` and the normalization written as `P(0)=1`. -/
theorem square_free_cardinality_bound_sqrt (N : ℕ) (A : Finset ℕ)
    (a₀ : ℝ) (c : ℕ → ℝ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (hfree : ∀ a ∈ A, ∀ b ∈ A, ∀ n : ℕ, 1 ≤ n → a + n ^ 2 ≠ b)
    (ha₀ : 0 ≤ a₀)
    (hpos : ∀ θ : ℝ, 0 ≤ a₀ + ∑ n ∈ Finset.Icc 1 (Nat.sqrt N),
      c n * Real.cos (2 * Real.pi * (n : ℝ) ^ 2 * θ))
    (hnorm : a₀ + ∑ n ∈ Finset.Icc 1 (Nat.sqrt N),
      c n * Real.cos (2 * Real.pi * (n : ℝ) ^ 2 * 0) = 1) :
    (A.card : ℝ) ≤ a₀ * (2 * N + 1) := by
  apply square_free_cardinality_bound N A (Finset.Icc 1 (Nat.sqrt N)) a₀ c hA
  · intro n hn
    exact ⟨(Finset.mem_Icc.mp hn).1, Nat.le_sqrt'.mp (Finset.mem_Icc.mp hn).2⟩
  · intro a ha b hb n hn
    exact hfree a ha b hb n (Finset.mem_Icc.mp hn).1
  · exact ha₀
  · exact hpos
  · simpa using hnorm

end Squares.Corollary
