import SimplexDensity.Arithmetic
import SimplexDensity.Trace
import SimplexDensity.LatticeGeometry
import SimplexDensity.LatticePoints
import SimplexDensity.LatticeDuality
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dyadic summation in the integer matrix count

The analytic/lattice inputs are explicit hypotheses in this file:
the number of flags in each pair of dyadic determinant ranges, and the
number of matrices giving one fixed pair of row lattices.  Neither Kim's
mean value formula nor the lattice-point estimate is asserted here.

The finite decomposition, cancellation of determinant powers, geometric
summation, and exponent arithmetic are proved below.
-/

noncomputable section
open scoped BigOperators
open MeasureTheory
open Module
open SimplexDensity.LatticeGeometry

namespace SimplexDensity.LatticeCount

/-- The average-to-fixed-lattice argument used after Kim's formula. The
geometric transport must supply a set of positive measure on which the
enlarged-height flag count dominates the fixed-lattice count. -/
theorem fixed_count_le_of_mean {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {U : Set X} (hU : MeasurableSet U)
    (hUfinite : μ U ≠ ⊤) (hUpos : 0 < μ.real U)
    {F : X → ℝ} (hF : MeasureTheory.Integrable F μ)
    (hFnonneg : ∀ x, 0 ≤ F x) {N M : ℝ}
    (hlocal : ∀ x ∈ U, N ≤ F x)
    (hmean : ∫ x, F x ∂μ = M) : N ≤ M / μ.real U := by
  apply (le_div_iff₀ hUpos).mpr
  calc
    N * μ.real U ≤ ∫ x in U, F x ∂μ :=
      MeasureTheory.setIntegral_ge_of_const_le_real hU hUfinite hlocal hF.integrableOn
    _ ≤ ∫ x, F x ∂μ :=
      MeasureTheory.setIntegral_le_integral hF (Filter.Eventually.of_forall hFnonneg)
    _ = M := hmean

/-- Applying the preceding transfer to a two-height mean formula. The
constant absorbs the fixed neighborhood mass and the determinant distortion. -/
theorem two_height_count_le_of_mean {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {U : Set X} (hU : MeasurableSet U)
    (hUfinite : μ U ≠ ⊤) (hUpos : 0 < μ.real U)
    {F : X → ℝ} (hF : MeasureTheory.Integrable F μ)
    (hFnonneg : ∀ x, 0 ≤ F x) {N A c₁ c₂ H₁ H₂ : ℝ} (d₂ nd₁ : ℕ)
    (hlocal : ∀ x ∈ U, N ≤ F x)
    (hmean : ∫ x, F x ∂μ = A * (c₁ * H₁) ^ d₂ * (c₂ * H₂) ^ nd₁) :
    N ≤ (A * c₁ ^ d₂ * c₂ ^ nd₁ / μ.real U) * H₁ ^ d₂ * H₂ ^ nd₁ := by
  calc
    N ≤ (A * (c₁ * H₁) ^ d₂ * (c₂ * H₂) ^ nd₁) / μ.real U :=
      fixed_count_le_of_mean μ hU hUfinite hUpos hF hFnonneg hlocal hmean
    _ = (A * c₁ ^ d₂ * c₂ ^ nd₁ / μ.real U) * H₁ ^ d₂ * H₂ ^ nd₁ := by
      simp only [mul_pow]
      ring

/-- A geometric sum with ratio at least two is at most twice its final term. -/
theorem geometric_sum_le {q : ℝ} (hq : 2 ≤ q) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), q ^ j ≤ 2 * q ^ J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hp : 0 ≤ q ^ J := pow_nonneg (by linarith) J
      nlinarith [mul_nonneg (show 0 ≤ q - 2 by linarith) hp]

theorem geometric_fin_sum_le {q : ℝ} (hq : 2 ≤ q) (J : ℕ) :
    ∑ j : Fin (J + 1), q ^ j.val ≤ 2 * q ^ J := by
  simpa only [Fin.sum_univ_eq_sum_range] using geometric_sum_le hq J

/-- Dyadic sums whose growth exponents are positive have a uniform factor two. -/
theorem dyadic_sum_le {a : ℕ} (ha : 0 < a) (J : ℕ) :
    ∑ j : Fin (J + 1), ((2 : ℝ) ^ a) ^ j.val ≤ 2 * ((2 : ℝ) ^ a) ^ J := by
  apply geometric_fin_sum_le
  simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_iff.mpr ha)

abbrev Bins (J₁ J₂ : ℕ) := Fin (J₁ + 1) × Fin (J₂ + 1)

/-- Abstract dyadic flag summation.  `flag_bound` is the two-height flag-count
input, and `row_bound` is the fixed-row-lattice multiplicity input.  Their
different determinant exponents cancel before the two geometric sums.

In the manuscript: `a = n-u-s`, `b = n-r-t`, and `E = r*s+u*t`.
-/
theorem dyadic_flag_sum_bound {F : Type*} [Fintype F]
    (J₁ J₂ s t a b E : ℕ) (bin : F → Bins J₁ J₂) (weight : F → ℝ)
    (R Cflag Crow : ℝ) (hR : 0 ≤ R) (hCf : 0 ≤ Cflag) (hCr : 0 ≤ Crow)
    (ha : 0 < a) (hb : 0 < b)
    (flag_bound : ∀ z : Bins J₁ J₂,
      (Fintype.card {f : F // bin f = z} : ℝ) ≤
        Cflag * (2 : ℝ) ^ (z.1.val * (s + a)) * (2 : ℝ) ^ (z.2.val * (t + b)))
    (row_bound : ∀ f,
      weight f ≤ Crow * R ^ E /
        ((2 : ℝ) ^ ((bin f).1.val * s) * (2 : ℝ) ^ ((bin f).2.val * t))) :
    ∑ f : F, weight f ≤
      4 * Cflag * Crow * R ^ E * ((2 : ℝ) ^ a) ^ J₁ * ((2 : ℝ) ^ b) ^ J₂ := by
  classical
  have hbin : ∀ z : Bins J₁ J₂,
      ∑ f : {f : F // bin f = z}, weight f.val ≤
        Cflag * Crow * R ^ E * ((2 : ℝ) ^ a) ^ z.1.val * ((2 : ℝ) ^ b) ^ z.2.val := by
    intro z
    let w := Crow * R ^ E / ((2 : ℝ) ^ (z.1.val * s) * (2 : ℝ) ^ (z.2.val * t))
    have hw : 0 ≤ w := by dsimp [w]; positivity
    calc
      ∑ f : {f : F // bin f = z}, weight f.val ≤
          ∑ _f : {f : F // bin f = z}, w := by
        apply Finset.sum_le_sum
        intro f hf
        simpa only [f.property] using row_bound f.val
      _ = (Fintype.card {f : F // bin f = z} : ℝ) * w := by simp
      _ ≤ (Cflag * (2 : ℝ) ^ (z.1.val * (s + a)) *
          (2 : ℝ) ^ (z.2.val * (t + b))) * w :=
        mul_le_mul_of_nonneg_right (flag_bound z) hw
      _ = Cflag * Crow * R ^ E * ((2 : ℝ) ^ a) ^ z.1.val *
          ((2 : ℝ) ^ b) ^ z.2.val := by
        dsimp [w]
        simp only [Nat.mul_add, pow_add, ← pow_mul]
        rw [Nat.mul_comm a z.1.val, Nat.mul_comm b z.2.val]
        field_simp
  have h₁ := dyadic_sum_le ha J₁
  have h₂ := dyadic_sum_le hb J₂
  have hsum₂ : 0 ≤ ∑ j : Fin (J₂ + 1), ((2 : ℝ) ^ b) ^ j.val :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hc : 0 ≤ Cflag * Crow * R ^ E := by positivity
  calc
    ∑ f : F, weight f =
        ∑ z : Bins J₁ J₂, ∑ f : {f : F // bin f = z}, weight f.val :=
      (Fintype.sum_fiberwise bin weight).symm
    _ ≤ ∑ z : Bins J₁ J₂,
        Cflag * Crow * R ^ E * ((2 : ℝ) ^ a) ^ z.1.val * ((2 : ℝ) ^ b) ^ z.2.val :=
      Finset.sum_le_sum (fun z _ => hbin z)
    _ = (Cflag * Crow * R ^ E) *
        ((∑ j : Fin (J₁ + 1), ((2 : ℝ) ^ a) ^ j.val) *
         (∑ j : Fin (J₂ + 1), ((2 : ℝ) ^ b) ^ j.val)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ (Cflag * Crow * R ^ E) *
        ((2 * ((2 : ℝ) ^ a) ^ J₁) * (2 * ((2 : ℝ) ^ b) ^ J₂)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact mul_le_mul h₁ h₂ hsum₂ (by positivity)
    _ = 4 * Cflag * Crow * R ^ E * ((2 : ℝ) ^ a) ^ J₁ * ((2 : ℝ) ^ b) ^ J₂ := by ring

/-- Convert the two terminal dyadic scales into powers of the box radius.
The constants `D₁,D₂` record the uniform determinant bounds. -/
theorem terminal_dyadic_bound (J₁ J₂ a b E r u : ℕ)
    {R C D₁ D₂ : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hD₁ : 0 ≤ D₁) (_hD₂ : 0 ≤ D₂)
    (h₁ : (2 : ℝ) ^ J₁ ≤ D₁ * R ^ r)
    (h₂ : (2 : ℝ) ^ J₂ ≤ D₂ * R ^ u) :
    C * R ^ E * ((2 : ℝ) ^ a) ^ J₁ * ((2 : ℝ) ^ b) ^ J₂ ≤
      (C * D₁ ^ a * D₂ ^ b) * R ^ (E + r * a + u * b) := by
  have hp₁ : ((2 : ℝ) ^ a) ^ J₁ ≤ (D₁ * R ^ r) ^ a := by
    rw [← pow_mul, Nat.mul_comm a J₁, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h₁ a
  have hp₂ : ((2 : ℝ) ^ b) ^ J₂ ≤ (D₂ * R ^ u) ^ b := by
    rw [← pow_mul, Nat.mul_comm b J₂, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h₂ b
  calc
    C * R ^ E * ((2 : ℝ) ^ a) ^ J₁ * ((2 : ℝ) ^ b) ^ J₂ ≤
        C * R ^ E * (D₁ * R ^ r) ^ a * (D₂ * R ^ u) ^ b := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hp₁ (by positivity)
      · exact hp₂
      · positivity
      · positivity
    _ = (C * D₁ ^ a * D₂ ^ b) * R ^ (E + r * a + u * b) := by
      simp only [mul_pow, pow_add, pow_mul]
      ring

/-- The exponent produced by fixed-row multiplicities and the two dyadic sums. -/
theorem dyadic_exponent_eq {n s t r u : ℕ}
    (hn : s + t < n) (hr : r ≤ s) (hu : u ≤ t) :
    r * s + u * t + r * (n - u - s) + u * (n - r - t) =
      n * (r + u) - 2 * r * u := by
  have h₁ : n - u - s + u + s = n := by omega
  have h₂ : n - r - t + r + t = n := by omega
  have h : (r * s + u * t + r * (n - u - s) + u * (n - r - t)) +
      2 * r * u = n * (r + u) := by nlinarith
  omega

/-- Rank-exponent maximization for the natural exponents used in real powers. -/
theorem rank_exponent_le {n s t r u : ℕ}
    (hr : r ≤ s) (hu : u ≤ t) (hs : 2 * s ≤ n) (ht : 2 * t ≤ n) :
    n * (r + u) - 2 * r * u ≤ n * (s + t) - 2 * s * t := by
  have hz := orthogonality_rank_exponent_le (n := (n : ℤ))
    (s := (s : ℤ)) (t := (t : ℤ)) (r := (r : ℤ)) (u := (u : ℤ))
    (by exact_mod_cast hr) (by exact_mod_cast hu)
    (by exact_mod_cast hs) (by exact_mod_cast ht)
  have hru : 2 * r * u ≤ n * (r + u) := by nlinarith
  have hst : 2 * s * t ≤ n * (s + t) := by nlinarith
  unfold orthogonalityRankExponent at hz
  exact_mod_cast hz

/-- Every fixed rank contribution has the claimed exponent, conditional on
the flag-count and fixed-row-lattice estimates displayed in the manuscript. -/
theorem fixed_rank_count_bound {F : Type*} [Fintype F]
    (J₁ J₂ n s t r u : ℕ) (bin : F → Bins J₁ J₂) (weight : F → ℝ)
    (R Cflag Crow D₁ D₂ : ℝ) (hR : 1 ≤ R)
    (hCf : 0 ≤ Cflag) (hCr : 0 ≤ Crow) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hn : s + t < n) (hr : r ≤ s) (hu : u ≤ t)
    (hs : 2 * s ≤ n) (ht : 2 * t ≤ n)
    (cutoff₁ : (2 : ℝ) ^ J₁ ≤ D₁ * R ^ r)
    (cutoff₂ : (2 : ℝ) ^ J₂ ≤ D₂ * R ^ u)
    (flag_bound : ∀ z : Bins J₁ J₂,
      (Fintype.card {f : F // bin f = z} : ℝ) ≤
        Cflag * (2 : ℝ) ^ (z.1.val * (n - u)) *
          (2 : ℝ) ^ (z.2.val * (n - r)))
    (row_bound : ∀ f,
      weight f ≤ Crow * R ^ (r * s + u * t) /
        ((2 : ℝ) ^ ((bin f).1.val * s) * (2 : ℝ) ^ ((bin f).2.val * t))) :
    ∑ f : F, weight f ≤
      (4 * Cflag * Crow * D₁ ^ (n - u - s) * D₂ ^ (n - r - t)) *
        R ^ (n * (s + t) - 2 * s * t) := by
  have ha : 0 < n - u - s := by omega
  have hb : 0 < n - r - t := by omega
  have hsa : s + (n - u - s) = n - u := by omega
  have htb : t + (n - r - t) = n - r := by omega
  have hsum := dyadic_flag_sum_bound J₁ J₂ s t (n - u - s) (n - r - t)
    (r * s + u * t) bin weight R Cflag Crow (by linarith) hCf hCr ha hb
    (by simpa only [hsa, htb] using flag_bound) row_bound
  have hterminal := terminal_dyadic_bound J₁ J₂ (n - u - s) (n - r - t)
    (r * s + u * t) r u (C := 4 * Cflag * Crow)
    (by linarith : 0 ≤ R) (by positivity) hD₁ hD₂ cutoff₁ cutoff₂
  rw [dyadic_exponent_eq hn hr hu] at hterminal
  have hpow := pow_le_pow_right₀ hR (rank_exponent_le hr hu hs ht)
  exact hsum.trans (hterminal.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))

/-- Summation over the finitely many possible rank pairs introduces only a
constant depending on the two numbers of rows. -/
theorem sum_rank_counts_bound (s t e : ℕ) (count : Fin (s + 1) × Fin (t + 1) → ℝ)
    {R C : ℝ} (h : ∀ z, count z ≤ C * R ^ e) :
    ∑ z, count z ≤ ((s + 1 : ℕ) * (t + 1 : ℕ) : ℝ) * C * R ^ e := by
  calc
    ∑ z, count z ≤ ∑ _z : Fin (s + 1) × Fin (t + 1), C * R ^ e :=
      Finset.sum_le_sum (fun z _ => h z)
    _ = ((s + 1 : ℕ) * (t + 1 : ℕ) : ℝ) * C * R ^ e := by simp [mul_assoc]


theorem bounded_entry_card (R : ℕ) : Fintype.card (Trace.BoundedEntry R) = 2 * R + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]
  omega

theorem bounded_matrix_card (R s n : ℕ) :
    Fintype.card (Trace.BoundedMatrix R s n) = (2 * R + 1) ^ (s * n) := by
  change Fintype.card (Fin s → Fin n → Trace.BoundedEntry R) = _
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    bounded_entry_card, ← pow_mul, Nat.mul_comm n s]

theorem integerMatrix_injective {R s n : ℕ} :
    Function.Injective (@Trace.integerMatrix R s n) := by
  intro A B h
  ext i j
  exact congrFun (congrFun h i) j

theorem zero_left_count_le (R s t n : ℕ) :
    Fintype.card {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.1 = 0} ≤
      (2 * R + 1) ^ (t * n) := by
  let f : {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.1 = 0} →
      Trace.BoundedMatrix R t n := fun p => p.val.val.2
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact integerMatrix_injective (a.property.trans b.property.symm)
    · exact h
  simpa only [bounded_matrix_card] using Fintype.card_le_of_injective f hf

theorem zero_right_count_le (R s t n : ℕ) :
    Fintype.card {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.2 = 0} ≤
      (2 * R + 1) ^ (s * n) := by
  let f : {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.2 = 0} →
      Trace.BoundedMatrix R s n := fun p => p.val.val.1
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact h
    · exact integerMatrix_injective (a.property.trans b.property.symm)
  simpa only [bounded_matrix_card] using Fintype.card_le_of_injective f hf

theorem bounded_matrix_card_le {R : ℕ} (hR : 1 ≤ R) (s n : ℕ) :
    (Fintype.card (Trace.BoundedMatrix R s n) : ℝ) ≤
      (3 : ℝ) ^ (s * n) * (R : ℝ) ^ (s * n) := by
  rw [bounded_matrix_card]
  norm_cast
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem zero_left_count_bound {R : ℕ} (hR : 1 ≤ R) (n s t : ℕ)
    (hs : 2 * s ≤ n) (ht : 2 * t ≤ n) :
    (Fintype.card {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.1 = 0} : ℝ) ≤
      (3 : ℝ) ^ (t * n) * (R : ℝ) ^ (n * (s + t) - 2 * s * t) := by
  have hcount : (Fintype.card
      {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.1 = 0} : ℝ) ≤
      (Fintype.card (Trace.BoundedMatrix R t n) : ℝ) := by
    exact_mod_cast (by simpa only [bounded_matrix_card] using zero_left_count_le R s t n)
  have he := rank_exponent_le (r := 0) (u := t) (Nat.zero_le s) le_rfl hs ht
  simp only [zero_add, Nat.mul_zero, Nat.zero_mul, Nat.sub_zero] at he
  have hpow : (R : ℝ) ^ (t * n) ≤ (R : ℝ) ^ (n * (s + t) - 2 * s * t) := by
    apply pow_le_pow_right₀ (by exact_mod_cast hR)
    simpa only [Nat.mul_comm t n] using he
  exact hcount.trans ((bounded_matrix_card_le hR t n).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity)))

theorem zero_right_count_bound {R : ℕ} (hR : 1 ≤ R) (n s t : ℕ)
    (hs : 2 * s ≤ n) (ht : 2 * t ≤ n) :
    (Fintype.card {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.2 = 0} : ℝ) ≤
      (3 : ℝ) ^ (s * n) * (R : ℝ) ^ (n * (s + t) - 2 * s * t) := by
  have hcount : (Fintype.card
      {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.2 = 0} : ℝ) ≤
      (Fintype.card (Trace.BoundedMatrix R s n) : ℝ) := by
    exact_mod_cast (by simpa only [bounded_matrix_card] using zero_right_count_le R s t n)
  have he := rank_exponent_le (r := s) (u := 0) le_rfl (Nat.zero_le t) hs ht
  simp only [add_zero, Nat.mul_zero, Nat.sub_zero] at he
  have hpow : (R : ℝ) ^ (s * n) ≤ (R : ℝ) ^ (n * (s + t) - 2 * s * t) := by
    apply pow_le_pow_right₀ (by exact_mod_cast hR)
    simpa only [Nat.mul_comm s n] using he
  exact hcount.trans ((bounded_matrix_card_le hR s n).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity)))

theorem card_le_zero_parts_and_nonzero {X : Type*} [Fintype X] (P Q : X → Prop)
    [DecidablePred P] [DecidablePred Q] :
    Fintype.card X ≤ Fintype.card {x // P x} + Fintype.card {x // Q x} +
      Fintype.card {x // ¬ P x ∧ ¬ Q x} := by
  classical
  let A := Finset.univ.filter P
  let B := Finset.univ.filter Q
  let D := Finset.univ.filter (fun x => ¬ P x ∧ ¬ Q x)
  have hcover : (Finset.univ : Finset X) = A ∪ B ∪ D := by
    ext x
    simp only [A, B, D, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    tauto
  have hcard : Fintype.card X ≤ A.card + B.card + D.card := by
    calc
      Fintype.card X = (A ∪ B ∪ D).card := by rw [← hcover, Finset.card_univ]
      _ ≤ (A ∪ B).card + D.card := Finset.card_union_le _ _
      _ ≤ A.card + B.card + D.card := Nat.add_le_add_right (Finset.card_union_le A B) _
  simpa only [A, B, D, Fintype.card_subtype] using hcard

/-- The remaining appendix task can be stated entirely on nonzero matrix
pairs: the two zero-matrix contributions are proved here directly. -/
theorem orthogonal_count_bound_of_nonzero_bound {R : ℕ} (hR : 1 ≤ R) (n s t : ℕ)
    (hs : 2 * s ≤ n) (ht : 2 * t ≤ n) {C : ℝ}
    (hNZ : (Fintype.card {p : Trace.OrthogonalPairs R s t n //
        Trace.integerMatrix p.val.1 ≠ 0 ∧ Trace.integerMatrix p.val.2 ≠ 0} : ℝ) ≤
      C * (R : ℝ) ^ (n * (s + t) - 2 * s * t)) :
    (Trace.orthogonalPairCount R s t n : ℝ) ≤
      ((3 : ℝ) ^ (t * n) + (3 : ℝ) ^ (s * n) + C) *
        (R : ℝ) ^ (n * (s + t) - 2 * s * t) := by
  classical
  have hsplit := card_le_zero_parts_and_nonzero
    (fun p : Trace.OrthogonalPairs R s t n => Trace.integerMatrix p.val.1 = 0)
    (fun p : Trace.OrthogonalPairs R s t n => Trace.integerMatrix p.val.2 = 0)
  have hreal : (Trace.orthogonalPairCount R s t n : ℝ) ≤
      (Fintype.card {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.1 = 0} : ℝ) +
      (Fintype.card {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.2 = 0} : ℝ) +
      (Fintype.card {p : Trace.OrthogonalPairs R s t n //
        Trace.integerMatrix p.val.1 ≠ 0 ∧ Trace.integerMatrix p.val.2 ≠ 0} : ℝ) := by
    exact_mod_cast hsplit
  have hL := zero_left_count_bound hR n s t hs ht
  have hR' := zero_right_count_bound hR n s t hs ht
  nlinarith



/-- Integer vectors in the box that belong to one specified lattice. -/
abbrev BoundedLatticePoints {n : ℕ} (R : ℕ) (L : Submodule ℤ (Fin n → ℤ)) :=
  {x : Fin n → Trace.BoundedEntry R // (fun j => (x j).val) ∈ L}

def latticePointCount {n : ℕ} (R : ℕ) (L : Submodule ℤ (Fin n → ℤ)) : ℕ := by
  classical
  exact Fintype.card (BoundedLatticePoints R L)

theorem rankedFlag_left_rows_mem {R s t n r u : ℕ}
    (F : RankedFlags R s t n r u) (p : RankedPairs R s t n r u)
    (hp : rankedFlagEncoding p = F) (i : Fin s) :
    Trace.integerMatrix p.val.val.1 i ∈ F.val.lower := by
  have hflag := congrArg Subtype.val hp
  change inducedIntegerFlag p.val = F.val at hflag
  rw [← hflag, inducedIntegerFlag_lower]
  exact row_mem_saturatedRowLattice _ _

theorem rankedFlag_right_rows_mem {R s t n r u : ℕ}
    (F : RankedFlags R s t n r u) (p : RankedPairs R s t n r u)
    (hp : rankedFlagEncoding p = F) (i : Fin t) :
    Trace.integerMatrix p.val.val.2 i ∈ integerOrthogonal F.val.upper := by
  have hflag := congrArg Subtype.val hp
  change inducedIntegerFlag p.val = F.val at hflag
  rw [← hflag, inducedIntegerFlag_recovers_right]
  exact row_mem_saturatedRowLattice _ _

/-- The fixed-flag multiplicity is bounded by independently choosing its rows
from the two actual saturated row lattices. -/
theorem rankedFlagMultiplicity_le_pointCounts {R s t n r u : ℕ}
    (F : RankedFlags R s t n r u) :
    rankedFlagMultiplicity F ≤ latticePointCount R F.val.lower ^ s *
      latticePointCount R (integerOrthogonal F.val.upper) ^ t := by
  classical
  let f : {p : RankedPairs R s t n r u // rankedFlagEncoding p = F} →
      (Fin s → BoundedLatticePoints R F.val.lower) ×
      (Fin t → BoundedLatticePoints R (integerOrthogonal F.val.upper)) := fun p =>
    (fun i => ⟨p.val.val.val.1 i, rankedFlag_left_rows_mem F p.val p.property i⟩,
     fun i => ⟨p.val.val.val.2 i, rankedFlag_right_rows_mem F p.val p.property i⟩)
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) i)
    · funext i
      exact congrArg Subtype.val (congrFun (congrArg Prod.snd h) i)
  have h := Fintype.card_le_of_injective f hf
  simpa only [rankedFlagMultiplicity, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, latticePointCount] using h

/-- The geometric point estimate implies the manuscript's fixed-row-lattice
multiplicity estimate. -/
theorem rankedFlagMultiplicity_bound {R s t n r u : ℕ}
    (F : RankedFlags R s t n r u) {CL CR : ℝ} (hCL : 0 ≤ CL) (_hCR : 0 ≤ CR)
    (hleft : (latticePointCount R F.val.lower : ℝ) ≤
      CL * (R : ℝ) ^ r / latticeDet F.val.lower)
    (hright : (latticePointCount R (integerOrthogonal F.val.upper) : ℝ) ≤
      CR * (R : ℝ) ^ u / latticeDet (integerOrthogonal F.val.upper)) :
    (rankedFlagMultiplicity F : ℝ) ≤
      (CL ^ s * CR ^ t) * (R : ℝ) ^ (r * s + u * t) /
        (latticeDet F.val.lower ^ s * latticeDet (integerOrthogonal F.val.upper) ^ t) := by
  have hL := pow_le_pow_left₀ (by positivity) hleft s
  have hR := pow_le_pow_left₀ (by positivity) hright t
  calc
    (rankedFlagMultiplicity F : ℝ) ≤
        (latticePointCount R F.val.lower : ℝ) ^ s *
          (latticePointCount R (integerOrthogonal F.val.upper) : ℝ) ^ t := by
      exact_mod_cast rankedFlagMultiplicity_le_pointCounts F
    _ ≤ (CL * (R : ℝ) ^ r / latticeDet F.val.lower) ^ s *
        (CR * (R : ℝ) ^ u / latticeDet (integerOrthogonal F.val.upper)) ^ t := by
      exact mul_le_mul hL hR (by positivity)
        (pow_nonneg (div_nonneg (by positivity) (latticeDet_nonneg _)) _)
    _ = (CL ^ s * CR ^ t) * (R : ℝ) ^ (r * s + u * t) /
        (latticeDet F.val.lower ^ s * latticeDet (integerOrthogonal F.val.upper) ^ t) := by
      simp only [div_pow, mul_pow, pow_add, pow_mul]
      ring

abbrev BoundedPrimitiveFlags (n r d₂ : ℕ) (H₁ H₂ : ℝ) :=
  {F : PrimitiveFlag n // finrank ℤ F.lower = r ∧ finrank ℤ F.upper = d₂ ∧
    latticeDet F.lower ≤ H₁ ∧ latticeDet F.upper ≤ H₂}

/-- The exact external two-height estimate needed from Kim's mean formula
and the local transport argument. Finiteness is part of the assertion. -/
def TwoHeightFlagCountBound (n r d₂ : ℕ) (C : ℝ) : Prop :=
  ∀ H₁ H₂ : ℝ, 1 ≤ H₁ → 1 ≤ H₂ →
    Finite (BoundedPrimitiveFlags n r d₂ H₁ H₂) ∧
      (Nat.card (BoundedPrimitiveFlags n r d₂ H₁ H₂) : ℝ) ≤ C * H₁ ^ d₂ * H₂ ^ (n - r)

theorem exists_bounded_dyadic_bin {x U : ℝ} (hx : 1 ≤ x) (hxu : x ≤ U)
    {J : ℕ} (hU : U < (2 : ℝ) ^ (J + 1)) :
    ∃ j : Fin (J + 1), (2 : ℝ) ^ j.val ≤ x ∧ x < (2 : ℝ) ^ (j.val + 1) := by
  obtain ⟨j, hjlower, hjupper⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  have hj : j < J + 1 := by
    by_contra h
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_of_not_gt h)
    linarith
  exact ⟨⟨j, hj⟩, hjlower, hjupper⟩

theorem ranked_flag_bin_count_bound {R s t n r u J₁ J₂ : ℕ}
    (bin : RankedFlags R s t n r u → Bins J₁ J₂) {Cflag : ℝ}
    (hflag : TwoHeightFlagCountBound n r (n - u) Cflag)
    (hcomp : ∀ F : RankedFlags R s t n r u,
      latticeDet (integerOrthogonal F.val.upper) = latticeDet F.val.upper)
    (hleft : ∀ F, latticeDet F.val.lower < (2 : ℝ) ^ ((bin F).1.val + 1))
    (hright : ∀ F, latticeDet (integerOrthogonal F.val.upper) <
      (2 : ℝ) ^ ((bin F).2.val + 1)) (z : Bins J₁ J₂) :
    (Fintype.card {F : RankedFlags R s t n r u // bin F = z} : ℝ) ≤
      (Cflag * (2 : ℝ) ^ (n - u) * (2 : ℝ) ^ (n - r)) *
        (2 : ℝ) ^ (z.1.val * (n - u)) * (2 : ℝ) ^ (z.2.val * (n - r)) := by
  classical
  let G := BoundedPrimitiveFlags n r (n - u) ((2 : ℝ) ^ (z.1.val + 1))
    ((2 : ℝ) ^ (z.2.val + 1))
  have hg := hflag ((2 : ℝ) ^ (z.1.val + 1)) ((2 : ℝ) ^ (z.2.val + 1))
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  let : Finite G := hg.1
  let f : {F : RankedFlags R s t n r u // bin F = z} → G := fun F =>
    ⟨F.val.val, (rankedFlag_ranks F.val).1, (rankedFlag_ranks F.val).2,
      by simpa only [F.property] using (hleft F.val).le,
      by simpa only [F.property, hcomp F.val] using (hright F.val).le⟩
  have hf : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun g : G => g.val) h
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card] at hcard
  calc
    (Fintype.card {F : RankedFlags R s t n r u // bin F = z} : ℝ) ≤ (Nat.card G : ℝ) := by
      exact_mod_cast hcard
    _ ≤ Cflag * ((2 : ℝ) ^ (z.1.val + 1)) ^ (n - u) *
        ((2 : ℝ) ^ (z.2.val + 1)) ^ (n - r) := hg.2
    _ = (Cflag * (2 : ℝ) ^ (n - u) * (2 : ℝ) ^ (n - r)) *
        (2 : ℝ) ^ (z.1.val * (n - u)) * (2 : ℝ) ^ (z.2.val * (n - r)) := by
      simp only [pow_add]
      ring

theorem ranked_flag_row_bound_in_bin {R s t n r u J₁ J₂ : ℕ}
    (bin : RankedFlags R s t n r u → Bins J₁ J₂) {CL CR : ℝ}
    (hCL : 0 ≤ CL) (hCR : 0 ≤ CR)
    (hleft : ∀ F : RankedFlags R s t n r u, (latticePointCount R F.val.lower : ℝ) ≤
      CL * (R : ℝ) ^ r / latticeDet F.val.lower)
    (hright : ∀ F : RankedFlags R s t n r u, (latticePointCount R (integerOrthogonal F.val.upper) : ℝ) ≤
      CR * (R : ℝ) ^ u / latticeDet (integerOrthogonal F.val.upper))
    (hbinleft : ∀ F, (2 : ℝ) ^ (bin F).1.val ≤ latticeDet F.val.lower)
    (hbinright : ∀ F, (2 : ℝ) ^ (bin F).2.val ≤ latticeDet (integerOrthogonal F.val.upper))
    (F : RankedFlags R s t n r u) :
    (rankedFlagMultiplicity F : ℝ) ≤ (CL ^ s * CR ^ t) * (R : ℝ) ^ (r * s + u * t) /
      ((2 : ℝ) ^ ((bin F).1.val * s) * (2 : ℝ) ^ ((bin F).2.val * t)) := by
  have hb := rankedFlagMultiplicity_bound F hCL hCR (hleft F) (hright F)
  apply hb.trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hL := pow_le_pow_left₀ (by positivity) (hbinleft F) s
  have hR := pow_le_pow_left₀ (by positivity) (hbinright F) t
  simpa only [← pow_mul] using mul_le_mul hL hR (by positivity)
    (pow_nonneg (latticeDet_nonneg _) _)

/-- Actual fixed-rank orthogonal matrix counting, reduced to the stated
geometry-of-numbers and primitive-flag estimates. The bin map is constructed
from the determinant bounds; the row multiplicities are proved above. -/
theorem actual_fixed_rank_count_bound {R s t n r u : ℕ}
    (hR : 1 ≤ R) (hn : s + t < n) (hr : r ≤ s) (hu : u ≤ t)
    (hs : 2 * s ≤ n) (ht : 2 * t ≤ n)
    {Cflag CL CR D₁ D₂ : ℝ} (hCf : 0 ≤ Cflag) (hCL : 0 ≤ CL) (hCR : 0 ≤ CR)
    (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hflag : TwoHeightFlagCountBound n r (n - u) Cflag)
    (hcomp : ∀ F : RankedFlags R s t n r u,
      latticeDet (integerOrthogonal F.val.upper) = latticeDet F.val.upper)
    (hdetleft : ∀ F : RankedFlags R s t n r u,
      1 ≤ latticeDet F.val.lower ∧ latticeDet F.val.lower ≤ D₁ * (R : ℝ) ^ r)
    (hdetright : ∀ F : RankedFlags R s t n r u,
      1 ≤ latticeDet (integerOrthogonal F.val.upper) ∧
        latticeDet (integerOrthogonal F.val.upper) ≤ D₂ * (R : ℝ) ^ u)
    (hpointleft : ∀ F : RankedFlags R s t n r u,
      (latticePointCount R F.val.lower : ℝ) ≤ CL * (R : ℝ) ^ r / latticeDet F.val.lower)
    (hpointright : ∀ F : RankedFlags R s t n r u,
      (latticePointCount R (integerOrthogonal F.val.upper) : ℝ) ≤
        CR * (R : ℝ) ^ u / latticeDet (integerOrthogonal F.val.upper)) :
    (Fintype.card (RankedPairs R s t n r u) : ℝ) ≤
      (4 * (Cflag * (2 : ℝ) ^ (n - u) * (2 : ℝ) ^ (n - r)) * (CL ^ s * CR ^ t) *
        D₁ ^ (n - u - s) * D₂ ^ (n - r - t)) *
          (R : ℝ) ^ (n * (s + t) - 2 * s * t) := by
  classical
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hscale₁ : 1 ≤ D₁ * (R : ℝ) ^ r := one_le_mul_of_one_le_of_one_le hD₁ (one_le_pow₀ hRR)
  have hscale₂ : 1 ≤ D₂ * (R : ℝ) ^ u := one_le_mul_of_one_le_of_one_le hD₂ (one_le_pow₀ hRR)
  obtain ⟨J₁, hJ₁lower, hJ₁upper⟩ := exists_nat_pow_near hscale₁ (by norm_num : (1 : ℝ) < 2)
  obtain ⟨J₂, hJ₂lower, hJ₂upper⟩ := exists_nat_pow_near hscale₂ (by norm_num : (1 : ℝ) < 2)
  have hchoose₁ := fun F => exists_bounded_dyadic_bin (hdetleft F).1 (hdetleft F).2 hJ₁upper
  have hchoose₂ := fun F => exists_bounded_dyadic_bin (hdetright F).1 (hdetright F).2 hJ₂upper
  choose j hjlower hjupper using hchoose₁
  choose l hllower hlupper using hchoose₂
  let bin : RankedFlags R s t n r u → Bins J₁ J₂ := fun F => (j F, l F)
  have hcount := fixed_rank_count_bound J₁ J₂ n s t r u bin
    (fun F => (rankedFlagMultiplicity F : ℝ)) (R : ℝ)
    (Cflag * (2 : ℝ) ^ (n - u) * (2 : ℝ) ^ (n - r)) (CL ^ s * CR ^ t) D₁ D₂ hRR
    (by positivity) (by positivity) (by linarith) (by linarith) hn hr hu hs ht hJ₁lower hJ₂lower
    (ranked_flag_bin_count_bound bin hflag hcomp hjupper hlupper)
    (ranked_flag_row_bound_in_bin bin hCL hCR hpointleft hpointright hjlower hllower)
  rw [rankedPairs_card_eq_sum_flags, Nat.cast_sum]
  exact hcount



theorem boundedMatrix_latticePoint_bound {R s n : ℕ} (M : Trace.BoundedMatrix R s n)
    (hrank : 0 < rowRank (Trace.integerMatrix M)) :
    (latticePointCount R (saturatedRowLattice (Trace.integerMatrix M)) : ℝ) ≤
      matrixPointConstant s n * (R : ℝ) ^ rowRank (Trace.integerMatrix M) /
        latticeDet (saturatedRowLattice (Trace.integerMatrix M)) := by
  classical
  let K := saturatedRowLattice (Trace.integerMatrix M)
  let x : BoundedLatticePoints R K → K := fun i => ⟨fun j => (i.val j).val, i.property⟩
  have hx : Function.Injective x := by
    intro i j h
    apply Subtype.ext
    funext k
    apply Subtype.ext
    exact congrFun (congrArg Subtype.val h) k
  apply saturatedRow_points_uniform_bound (Trace.integerMatrix M) x hx (by positivity) hrank
  · intro i j
    have h : |(M i j).val| ≤ (R : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (M i j).property)
    exact_mod_cast h
  · intro i j
    have h : |(i.val j).val| ≤ (R : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (i.val j).property)
    exact_mod_cast h

/-- The remaining lattice input is the primitive two-height flag estimate.
Determinant duality, determinant bounds and point estimates are proved. -/
structure MatrixLatticeEstimates (n s t : ℕ) where
  flagConstant : ℝ
  flagConstant_nonneg : 0 ≤ flagConstant
  flagCount : ∀ r u, 0 < r → r ≤ s → 0 < u → u ≤ t →
    TwoHeightFlagCountBound n r (n - u) flagConstant

theorem MatrixLatticeEstimates.complementDet {n s t : ℕ} (_E : MatrixLatticeEstimates n s t)
    (R : ℕ) (_hR : 1 ≤ R) (r u : ℕ) (_hr : 0 < r) (_hrs : r ≤ s)
    (_hu : 0 < u) (_hut : u ≤ t) (F : RankedFlags R s t n r u) :
    latticeDet (integerOrthogonal F.val.upper) = latticeDet F.val.upper :=
  latticeDet_integerOrthogonal F.val.upper F.val.upper_primitive

def MatrixLatticeEstimates.leftPointConstant {n s t : ℕ} (_E : MatrixLatticeEstimates n s t) : ℝ :=
  matrixPointConstant s n

def MatrixLatticeEstimates.rightPointConstant {n s t : ℕ} (_E : MatrixLatticeEstimates n s t) : ℝ :=
  matrixPointConstant t n

theorem MatrixLatticeEstimates.leftPointConstant_nonneg {n s t : ℕ} (E : MatrixLatticeEstimates n s t) :
    0 ≤ E.leftPointConstant := matrixPointConstant_nonneg s n

theorem MatrixLatticeEstimates.rightPointConstant_nonneg {n s t : ℕ} (E : MatrixLatticeEstimates n s t) :
    0 ≤ E.rightPointConstant := matrixPointConstant_nonneg t n

theorem MatrixLatticeEstimates.leftPoints {n s t : ℕ} (E : MatrixLatticeEstimates n s t)
    (R : ℕ) (_hR : 1 ≤ R) (r u : ℕ) (hr : 0 < r) (_hrs : r ≤ s)
    (_hu : 0 < u) (_hut : u ≤ t) (F : RankedFlags R s t n r u) :
    (latticePointCount R F.val.lower : ℝ) ≤
      E.leftPointConstant * (R : ℝ) ^ r / latticeDet F.val.lower := by
  obtain ⟨p, hp⟩ := F.property
  rw [← hp, inducedIntegerFlag_lower]
  have h := boundedMatrix_latticePoint_bound p.val.val.1 (by rw [p.property.1]; exact hr)
  rw [p.property.1] at h
  exact h

theorem MatrixLatticeEstimates.rightPoints {n s t : ℕ} (E : MatrixLatticeEstimates n s t)
    (R : ℕ) (_hR : 1 ≤ R) (r u : ℕ) (_hr : 0 < r) (_hrs : r ≤ s)
    (hu : 0 < u) (_hut : u ≤ t) (F : RankedFlags R s t n r u) :
    (latticePointCount R (integerOrthogonal F.val.upper) : ℝ) ≤
      E.rightPointConstant * (R : ℝ) ^ u / latticeDet (integerOrthogonal F.val.upper) := by
  obtain ⟨p, hp⟩ := F.property
  rw [← hp, inducedIntegerFlag_recovers_right]
  have h := boundedMatrix_latticePoint_bound p.val.val.2 (by rw [p.property.2]; exact hu)
  rw [p.property.2] at h
  exact h

def MatrixLatticeEstimates.leftDetConstant {n s t : ℕ} (_E : MatrixLatticeEstimates n s t) : ℝ :=
  (Nat.factorial s : ℝ) * (n + 1 : ℝ) ^ s

def MatrixLatticeEstimates.rightDetConstant {n s t : ℕ} (_E : MatrixLatticeEstimates n s t) : ℝ :=
  (Nat.factorial t : ℝ) * (n + 1 : ℝ) ^ t

theorem MatrixLatticeEstimates.leftDetConstant_ge_one {n s t : ℕ} (E : MatrixLatticeEstimates n s t) :
    1 ≤ E.leftDetConstant := by
  apply one_le_mul_of_one_le_of_one_le
  · exact_mod_cast Nat.factorial_pos s
  · apply one_le_pow₀
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

theorem MatrixLatticeEstimates.rightDetConstant_ge_one {n s t : ℕ} (E : MatrixLatticeEstimates n s t) :
    1 ≤ E.rightDetConstant := by
  apply one_le_mul_of_one_le_of_one_le
  · exact_mod_cast Nat.factorial_pos t
  · apply one_le_pow₀
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

theorem MatrixLatticeEstimates.leftDet {n s t : ℕ} (E : MatrixLatticeEstimates n s t)
    (R : ℕ) (_hR : 1 ≤ R) (r u : ℕ) (_hr : 0 < r) (_hrs : r ≤ s)
    (_hu : 0 < u) (_hut : u ≤ t) (F : RankedFlags R s t n r u) :
    1 ≤ latticeDet F.val.lower ∧ latticeDet F.val.lower ≤ E.leftDetConstant * (R : ℝ) ^ r := by
  refine ⟨latticeDet_ge_one _, ?_⟩
  obtain ⟨p, hp⟩ := F.property
  rw [← hp, inducedIntegerFlag_lower]
  have h := boundedMatrix_latticeDet_bound p.val.val.1
  rw [p.property.1] at h
  exact h

theorem MatrixLatticeEstimates.rightDet {n s t : ℕ} (E : MatrixLatticeEstimates n s t)
    (R : ℕ) (_hR : 1 ≤ R) (r u : ℕ) (_hr : 0 < r) (_hrs : r ≤ s)
    (_hu : 0 < u) (_hut : u ≤ t) (F : RankedFlags R s t n r u) :
    1 ≤ latticeDet (integerOrthogonal F.val.upper) ∧
      latticeDet (integerOrthogonal F.val.upper) ≤ E.rightDetConstant * (R : ℝ) ^ u := by
  refine ⟨latticeDet_ge_one _, ?_⟩
  obtain ⟨p, hp⟩ := F.property
  rw [← hp, inducedIntegerFlag_recovers_right]
  have h := boundedMatrix_latticeDet_bound p.val.val.2
  rw [p.property.2] at h
  exact h

def MatrixLatticeEstimates.rankConstant {n s t : ℕ} (E : MatrixLatticeEstimates n s t)
    (r u : ℕ) : ℝ :=
  4 * (E.flagConstant * (2 : ℝ) ^ (n - u) * (2 : ℝ) ^ (n - r)) *
    (E.leftPointConstant ^ s * E.rightPointConstant ^ t) *
      E.leftDetConstant ^ (n - u - s) * E.rightDetConstant ^ (n - r - t)

theorem MatrixLatticeEstimates.rankConstant_nonneg {n s t : ℕ}
    (E : MatrixLatticeEstimates n s t) (r u : ℕ) : 0 ≤ E.rankConstant r u := by
  have := E.flagConstant_nonneg
  have := E.leftPointConstant_nonneg
  have := E.rightPointConstant_nonneg
  have := E.leftDetConstant_ge_one
  have := E.rightDetConstant_ge_one
  dsimp [rankConstant]
  positivity

theorem rankedPairs_zero_left_bound {R s t n r u : ℕ}
    (hR : 1 ≤ R) (hs : 2 * s ≤ n) (ht : 2 * t ≤ n) (hr : r = 0) :
    (Fintype.card (RankedPairs R s t n r u) : ℝ) ≤
      (3 : ℝ) ^ (t * n) * (R : ℝ) ^ (n * (s + t) - 2 * s * t) := by
  let f : RankedPairs R s t n r u →
      {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.1 = 0} := fun p =>
    ⟨p.val, (rowRank_eq_zero_iff _).mp (p.property.1.trans hr)⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun a : {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.1 = 0}
      => a.val) h
  have hc : (Fintype.card (RankedPairs R s t n r u) : ℝ) ≤
      (Fintype.card {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.1 = 0} : ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective f hf
  exact hc.trans (zero_left_count_bound hR n s t hs ht)

theorem rankedPairs_zero_right_bound {R s t n r u : ℕ}
    (hR : 1 ≤ R) (hs : 2 * s ≤ n) (ht : 2 * t ≤ n) (hu : u = 0) :
    (Fintype.card (RankedPairs R s t n r u) : ℝ) ≤
      (3 : ℝ) ^ (s * n) * (R : ℝ) ^ (n * (s + t) - 2 * s * t) := by
  let f : RankedPairs R s t n r u →
      {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.2 = 0} := fun p =>
    ⟨p.val, (rowRank_eq_zero_iff _).mp (p.property.2.trans hu)⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun a : {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.2 = 0}
      => a.val) h
  have hc : (Fintype.card (RankedPairs R s t n r u) : ℝ) ≤
      (Fintype.card {p : Trace.OrthogonalPairs R s t n // Trace.integerMatrix p.val.2 = 0} : ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective f hf
  exact hc.trans (zero_right_count_bound hR n s t hs ht)

theorem MatrixLatticeEstimates.rankedPairs_bound {R s t n r u : ℕ}
    (E : MatrixLatticeEstimates n s t) (hR : 1 ≤ R) (hn : s + t < n)
    (hs : 2 * s ≤ n) (ht : 2 * t ≤ n) (hr : r ≤ s) (hu : u ≤ t) :
    (Fintype.card (RankedPairs R s t n r u) : ℝ) ≤
      ((3 : ℝ) ^ (t * n) + (3 : ℝ) ^ (s * n) + E.rankConstant r u) *
        (R : ℝ) ^ (n * (s + t) - 2 * s * t) := by
  have hc := E.rankConstant_nonneg r u
  by_cases hrzero : r = 0
  · have h := rankedPairs_zero_left_bound (u := u) hR hs ht hrzero
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (s * n)]
  by_cases huzero : u = 0
  · have h := rankedPairs_zero_right_bound (r := r) hR hs ht huzero
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (t * n)]
  have hrpos := Nat.pos_of_ne_zero hrzero
  have hupos := Nat.pos_of_ne_zero huzero
  have h := actual_fixed_rank_count_bound hR hn hr hu hs ht E.flagConstant_nonneg
    E.leftPointConstant_nonneg E.rightPointConstant_nonneg E.leftDetConstant_ge_one
    E.rightDetConstant_ge_one (E.flagCount r u hrpos hr hupos hu)
    (E.complementDet R hR r u hrpos hr hupos hu) (E.leftDet R hR r u hrpos hr hupos hu)
    (E.rightDet R hR r u hrpos hr hupos hu) (E.leftPoints R hR r u hrpos hr hupos hu)
    (E.rightPoints R hR r u hrpos hr hupos hu)
  change (Fintype.card (RankedPairs R s t n r u) : ℝ) ≤
    E.rankConstant r u * (R : ℝ) ^ (n * (s + t) - 2 * s * t) at h
  nlinarith [(show 0 ≤ (3 : ℝ) ^ (t * n) * (R : ℝ) ^ (n * (s + t) - 2 * s * t) by positivity),
    (show 0 ≤ (3 : ℝ) ^ (s * n) * (R : ℝ) ^ (n * (s + t) - 2 * s * t) by positivity)]

/-- The appendix orthogonality estimate follows for every positive radius
from the explicit lattice estimates above, with one constant independent of R. -/
theorem matrix_orthogonality_of_lattice_estimates {n s t : ℕ}
    (E : MatrixLatticeEstimates n s t) (hn : s + t < n)
    (hs : 2 * s ≤ n) (ht : 2 * t ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
      (Trace.orthogonalPairCount R s t n : ℝ) ≤ C * (R : ℝ) ^ (n * (s + t) - 2 * s * t) := by
  let c : Fin (s + 1) × Fin (t + 1) → ℝ := fun z =>
    (3 : ℝ) ^ (t * n) + (3 : ℝ) ^ (s * n) + E.rankConstant z.1.val z.2.val
  have hc : ∀ z, 0 ≤ c z := by
    intro z
    have := E.rankConstant_nonneg z.1.val z.2.val
    dsimp [c]
    positivity
  have hsum : 0 ≤ ∑ z, c z := Finset.sum_nonneg (fun z _ => hc z)
  refine ⟨1 + ∑ z, c z, by positivity, ?_⟩
  intro R hR
  rw [count_eq_sum_rankedPairs, Nat.cast_sum]
  calc
    ∑ z : Fin (s + 1) × Fin (t + 1), (Fintype.card (RankedPairs R s t n z.1.val z.2.val) : ℝ) ≤
        ∑ z, c z * (R : ℝ) ^ (n * (s + t) - 2 * s * t) := by
      apply Finset.sum_le_sum
      intro z hz
      exact E.rankedPairs_bound hR hn hs ht (Nat.le_of_lt_succ z.1.isLt) (Nat.le_of_lt_succ z.2.isLt)
    _ = (∑ z, c z) * (R : ℝ) ^ (n * (s + t) - 2 * s * t) := (Finset.sum_mul ..).symm
    _ ≤ (1 + ∑ z, c z) * (R : ℝ) ^ (n * (s + t) - 2 * s * t) := by
      gcongr
      linarith


end SimplexDensity.LatticeCount
