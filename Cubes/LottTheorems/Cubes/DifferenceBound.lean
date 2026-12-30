import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-!
# From a cosine witness to a difference bound

Finite Fourier orthogonality in the proof of Corollary 1.2 of Fan, Lott,
Magyar, Matolcsi and Ruzsa, *On the van der Corput property for cubes*
(arXiv:2611.05267v2). The frequencies may have signed coefficients.
-/

open scoped BigOperators ComplexConjugate
open Finset

namespace LottTheorems.Cubes

variable {L : ℕ} [NeZero L]

/-- The unnormalized Fourier sum of a finite set, with the positive sign
used in equation (33) of the paper. -/
noncomputable def indicatorSum (A : Finset ℕ) (j : ZMod L) : ℂ :=
  ∑ a ∈ A, ZMod.stdAddChar (j * (a : ZMod L))

private theorem conj_char (t : ZMod L) :
    conj (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  change conj (↑(ZMod.toCircle t) : ℂ) = ↑(ZMod.toCircle (-t))
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Orthogonality selects exactly the pairs with difference equal to the
specified frequency modulo the period. -/
theorem cosine_moment (A : Finset ℕ) (k : ZMod L) :
    ∑ j : ZMod L, (ZMod.stdAddChar (j * k)).re * Complex.normSq (indicatorSum A j) =
      ∑ a ∈ A, ∑ b ∈ A, if k + (a : ZMod L) = b then (L : ℝ) else 0 := by
  classical
  have expand (j : ZMod L) :
      ZMod.stdAddChar (j * k) * (Complex.normSq (indicatorSum A j) : ℂ) =
      ∑ a ∈ A, ∑ b ∈ A, ZMod.stdAddChar (j * (k + (a : ZMod L) - (b : ZMod L))) := by
    rw [← Complex.mul_conj, indicatorSum, map_sum]
    simp_rw [conj_char]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have orth (t : ZMod L) : ∑ j, ZMod.stdAddChar (j * t) =
      (if t = 0 then (L : ℂ) else 0) := by
    simpa using AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar L)
  have h : ∑ j : ZMod L, ZMod.stdAddChar (j * k) * (Complex.normSq (indicatorSum A j) : ℂ) =
      ∑ a ∈ A, ∑ b ∈ A, if k + (a : ZMod L) = b then (L : ℂ) else 0 := by
    simp_rw [expand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [orth, sub_eq_zero]
  apply_fun Complex.re at h
  simpa [Complex.re_sum, Complex.mul_re, apply_ite Complex.re] using h

private theorem sample_character (m : ℕ) (j : ZMod L) :
    (ZMod.stdAddChar (j * (m : ZMod L))).re =
      Real.cos (2 * Real.pi * (m : ℝ) * ((j.val : ℝ) / L)) := by
  have cast_arg : j * (m : ZMod L) = ((j.val * m : ℕ) : ZMod L) := by simp
  rw [cast_arg, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  have he : 2 * (Real.pi : ℂ) * Complex.I * ((j.val * m : ℕ) : ℂ) / (L : ℂ) =
      ((2 * Real.pi * (m : ℝ) * ((j.val : ℝ) / L) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_ofReal_mul_I_re]

/-- Equation (33) for an arbitrary finite list of frequencies in a set
avoided by the differences. The range and the period make modular and
integer equality agree for every difference tested here. -/
theorem weighted_fourier_identity {ι : Type*} (N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 N) (s : Finset ι) (freq : ι → ℕ) (w : ι → ℝ)
    (hdeg : ∀ i ∈ s, freq i ≤ N)
    (hfree : ∀ x ∈ A, ∀ y ∈ A, ∀ i ∈ s, x ≠ y + freq i) (a₀ : ℝ) :
    ∑ j : ZMod (2 * N + 1),
      (a₀ + ∑ i ∈ s, w i * Real.cos (2 * Real.pi * (freq i : ℝ) *
        ((j.val : ℝ) / (2 * N + 1 : ℕ)))) * Complex.normSq (indicatorSum A j) =
      (2 * (N : ℝ) + 1) * a₀ * A.card := by
  classical
  let L := 2 * N + 1
  have hinj {x y : ℕ} (hx : x < L) (hy : y < L) :
      ((x : ZMod L) = y) ↔ x = y := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  have hlt {a : ℕ} (ha : a ∈ A) : a < L := by
    have := (Finset.mem_Icc.mp (hA ha)).2
    dsimp [L]
    omega
  have diag : ∑ j : ZMod L, Complex.normSq (indicatorSum A j) = (L : ℝ) * A.card := by
    have h := cosine_moment (L := L) A 0
    simp only [mul_zero, AddChar.map_zero_eq_one, Complex.one_re, one_mul, zero_add] at h
    rw [h]
    have inner (a : ℕ) (ha : a ∈ A) :
        (∑ b ∈ A, if (a : ZMod L) = b then (L : ℝ) else 0) = L := by
      refine (sum_eq_single a ?_ ?_).trans (by simp)
      · intro b hb hba
        simp [show (a : ZMod L) ≠ b from fun h ↦ hba ((hinj (hlt ha) (hlt hb)).1 h).symm]
      · simp [ha]
    rw [Finset.sum_congr rfl inner]
    simp [mul_comm]
  have off (i : ι) (hi : i ∈ s) :
      ∑ j : ZMod L, Real.cos (2 * Real.pi * (freq i : ℝ) * ((j.val : ℝ) / L)) *
          Complex.normSq (indicatorSum A j) = 0 := by
    simp_rw [← sample_character (L := L)]
    rw [cosine_moment]
    refine sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ ?_
    refine if_neg ?_
    intro h
    have had := (Finset.mem_Icc.mp (hA ha)).2
    have hid := hdeg i hi
    have hsmall : freq i + a < L := by dsimp [L]; omega
    rw [← Nat.cast_add] at h
    exact hfree b hb a ha i hi (by simpa [add_comm] using ((hinj hsmall (hlt hb)).1 h).symm)
  change (∑ j : ZMod L, (a₀ + _) * Complex.normSq (indicatorSum A j)) = _
  simp_rw [add_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, diag, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_zero (fun i hi ↦ by exact mul_eq_zero_of_right _ (by simpa only [mul_assoc] using off i hi)), add_zero]
  dsimp [L]
  push_cast
  ring

/-- A normalized, nonnegative cosine polynomial of degree at most `N`
bounds the size of a set avoiding its frequencies, as in equation (3). -/
theorem card_le_of_cosine_witness {ι : Type*} (N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 N) (s : Finset ι) (freq : ι → ℕ) (w : ι → ℝ)
    (hdeg : ∀ i ∈ s, freq i ≤ N)
    (hfree : ∀ x ∈ A, ∀ y ∈ A, ∀ i ∈ s, x ≠ y + freq i)
    (a₀ : ℝ) (ha₀ : 0 ≤ a₀)
    (hnonneg : ∀ θ : ℝ, 0 ≤ a₀ + ∑ i ∈ s, w i * Real.cos (2 * Real.pi * (freq i : ℝ) * θ))
    (hnorm : a₀ + ∑ i ∈ s, w i * Real.cos (2 * Real.pi * (freq i : ℝ) * 0) = 1) :
    (A.card : ℝ) ≤ (2 * (N : ℝ) + 1) * a₀ := by
  classical
  let L := 2 * N + 1
  let P (θ : ℝ) := a₀ + ∑ i ∈ s, w i * Real.cos (2 * Real.pi * (freq i : ℝ) * θ)
  let F (j : ZMod L) := P ((j.val : ℝ) / L) * Complex.normSq (indicatorSum A j)
  have hf (j : ZMod L) : 0 ≤ F j := mul_nonneg (hnonneg _) (Complex.normSq_nonneg _)
  have hs : F 0 ≤ ∑ j, F j := Finset.single_le_sum (fun j _ ↦ hf j) (mem_univ 0)
  have h0 : F 0 = (A.card : ℝ) * A.card := by
    have hn : P 0 = 1 := hnorm
    simp [F, hn, indicatorSum, Complex.normSq_natCast]
  have hid : ∑ j, F j = (2 * (N : ℝ) + 1) * a₀ * A.card :=
    weighted_fourier_identity N A hA s freq w hdeg hfree a₀
  rw [h0, hid] at hs
  by_cases hcard : A.card = 0
  · rw [hcard, Nat.cast_zero]
    positivity
  · exact (le_of_mul_le_mul_right hs (by exact_mod_cast Nat.pos_of_ne_zero hcard))

/-- The finite difference-bound step in Corollary 1.2 for a cube witness
of length `M` with `M³ ≤ N`. -/
theorem card_le_of_cube_witness (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hfree : ∀ x ∈ A, ∀ y ∈ A, ∀ n : ℕ, 0 < n → x ≠ y + n ^ 3)
    (M : ℕ) (hM : M ^ 3 ≤ N) (a₀ : ℝ) (a : ℕ → ℝ) (ha₀ : 0 ≤ a₀)
    (hnonneg : ∀ θ : ℝ, 0 ≤ a₀ + ∑ n ∈ Finset.Icc 1 M,
      a n * Real.cos (2 * Real.pi * (n : ℝ)^3 * θ))
    (hnorm : a₀ + ∑ n ∈ Finset.Icc 1 M,
      a n * Real.cos (2 * Real.pi * (n : ℝ)^3 * 0) = 1) :
    (A.card : ℝ) ≤ (2 * (N : ℝ) + 1) * a₀ := by
  refine card_le_of_cosine_witness N A hA (Icc 1 M) (fun n ↦ n ^ 3) a
    (fun n hn ↦ (Nat.pow_le_pow_left (Finset.mem_Icc.mp hn).2 3).trans hM)
    (fun x hx y hy n hn ↦ hfree x hx y hy n (Finset.mem_Icc.mp hn).1)
    a₀ ha₀ ?_ ?_
  · simpa only [Nat.cast_pow] using hnonneg
  · simpa only [Nat.cast_pow] using hnorm

end LottTheorems.Cubes
