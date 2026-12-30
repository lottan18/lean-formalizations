import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Integral configurations

The objects here use the manuscript's box `[N] = {1, ..., N}`. Similarity
uses an arbitrary positive real squared scale, not just integral scales.
The integer squared distance avoids choosing a norm on a function space.
-/

noncomputable section
open scoped BigOperators

namespace SimplexDensity

abbrev Point (d : ℕ) := Fin d → ℤ
abbrev Configuration (K d : ℕ) := Fin K → Point d

def squaredDistance {d : ℕ} (x y : Point d) : ℤ :=
  ∑ k, (x k - y k) ^ 2

theorem squaredDistance_nonneg {d : ℕ} (x y : Point d) :
    0 ≤ squaredDistance x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem squaredDistance_self {d : ℕ} (x : Point d) :
    squaredDistance x x = 0 := by simp [squaredDistance]

theorem squaredDistance_comm {d : ℕ} (x y : Point d) :
    squaredDistance x y = squaredDistance y x := by
  unfold squaredDistance
  apply Finset.sum_congr rfl
  intro k _
  ring

@[simp] theorem squaredDistance_eq_zero {d : ℕ} (x y : Point d) :
    squaredDistance x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) => sq_nonneg (x k - y k))).mp h
    funext k
    have hk := hz k (Finset.mem_univ k)
    nlinarith [sq_nonneg (x k - y k)]
  · rintro rfl
    exact squaredDistance_self x

def inBox {d : ℕ} (N : ℕ) (x : Point d) : Prop :=
  ∀ k, 1 ≤ x k ∧ x k ≤ (N : ℤ)

def integerBox (d N : ℕ) : Finset (Point d) :=
  Fintype.piFinset fun _ => Finset.Icc (1 : ℤ) (N : ℤ)

@[simp] theorem mem_integerBox {d N : ℕ} {x : Point d} :
    x ∈ integerBox d N ↔ inBox N x := by
  simp [integerBox, Fintype.mem_piFinset, inBox]

@[simp] theorem card_integerBox (d N : ℕ) :
    (integerBox d N).card = N ^ d := by
  simp [integerBox, Fintype.card_piFinset]

def nondegenerate {K d : ℕ} (v : Configuration K d) : Prop :=
  AffineIndependent ℝ (fun i k => (v i k : ℝ))

theorem nondegenerate_injective {K d : ℕ} {v : Configuration K d}
    (hv : nondegenerate v) : Function.Injective v := by
  intro i j hij
  apply hv.injective
  simp only [hij]

/-- Squared-distance definition of similarity; the scale must be positive. -/
def SimilarCopy {K d : ℕ} (v z : Configuration K d) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ i j,
    (squaredDistance (z i) (z j) : ℝ) =
      t * (squaredDistance (v i) (v j) : ℝ)

def AvoidsSimilarCopies {K d : ℕ} (v : Configuration K d)
    (A : Finset (Point d)) : Prop :=
  ∀ z : Configuration K d, (∀ i, z i ∈ A) → ¬ SimilarCopy v z

theorem similarCopy_injective {K d : ℕ} {v z : Configuration K d}
    (hv : Function.Injective v) (hz : SimilarCopy v z) : Function.Injective z := by
  obtain ⟨t, ht, heq⟩ := hz
  intro i j hij
  have he := heq i j
  rw [hij, squaredDistance_self, Int.cast_zero] at he
  have hs : (squaredDistance (v i) (v j) : ℝ) = 0 :=
    (mul_eq_zero.mp he.symm).resolve_left (ne_of_gt ht)
  exact hv ((squaredDistance_eq_zero _ _).mp (by exact_mod_cast hs))

def IntegerShape {K d : ℕ} (v z : Configuration K d) (n : ℤ) : Prop :=
  ∀ i j, squaredDistance (z i) (z j) = n * squaredDistance (v i) (v j)

theorem integerShape_similarCopy {K d : ℕ} {v z : Configuration K d}
    {n : ℤ} (hn : 0 < n) (h : IntegerShape v z n) : SimilarCopy v z := by
  refine ⟨(n : ℝ), by exact_mod_cast hn, ?_⟩
  intro i j
  exact_mod_cast h i j

theorem avoids_integerShape {K d : ℕ} {v : Configuration K d}
    {A : Finset (Point d)} (hA : AvoidsSimilarCopies v A)
    {z : Configuration K d} (hz : ∀ i, z i ∈ A) {n : ℤ} (hn : 0 < n) :
    ¬ IntegerShape v z n := by
  intro h
  exact hA z hz (integerShape_similarCopy hn h)

/-- Affine rescaling, including the reflection used in the density increment. -/
def rescale {d : ℕ} (a : Point d) (q : ℤ) (x : Point d) : Point d :=
  fun k => a k + q * x k

theorem squaredDistance_rescale {d : ℕ} (a : Point d) (q : ℤ) (x y : Point d) :
    squaredDistance (rescale a q x) (rescale a q y) = q ^ 2 * squaredDistance x y := by
  unfold squaredDistance rescale
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem similarCopy_rescale {K d : ℕ} {v z : Configuration K d}
    (hz : SimilarCopy v z) (a : Point d) {q : ℤ} (hq : q ≠ 0) :
    SimilarCopy v (fun i => rescale a q (z i)) := by
  obtain ⟨t, ht, h⟩ := hz
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  refine ⟨(q : ℝ) ^ 2 * t, mul_pos (sq_pos_of_ne_zero hqr) ht, ?_⟩
  intro i j
  rw [squaredDistance_rescale]
  push_cast
  rw [h i j]
  ring

theorem avoidsSimilarCopies_pullback {K d : ℕ} {v : Configuration K d}
    {A B : Finset (Point d)} (hA : AvoidsSimilarCopies v A)
    (a : Point d) {q : ℤ} (hq : q ≠ 0)
    (hB : ∀ x ∈ B, rescale a q x ∈ A) : AvoidsSimilarCopies v B := by
  intro z hz hs
  exact hA (fun i => rescale a q (z i)) (fun i => hB _ (hz i))
    (similarCopy_rescale hs a hq)

def boxDensity {d : ℕ} (N : ℕ) (A : Finset (Point d)) : ℝ :=
  (A.card : ℝ) / (N : ℝ) ^ d

theorem boxDensity_nonneg {d N : ℕ} (A : Finset (Point d)) :
    0 ≤ boxDensity N A := by unfold boxDensity; positivity

theorem boxDensity_pos {d N : ℕ} {A : Finset (Point d)}
    (hN : 0 < N) (hA : A.Nonempty) : 0 < boxDensity N A := by
  unfold boxDensity
  exact div_pos (by exact_mod_cast hA.card_pos) (pow_pos (by exact_mod_cast hN) _)

theorem boxDensity_le_one {d N : ℕ} {A : Finset (Point d)}
    (hN : 0 < N) (hA : A ⊆ integerBox d N) : boxDensity N A ≤ 1 := by
  unfold boxDensity
  apply (div_le_one (pow_pos (by exact_mod_cast hN) _)).mpr
  have h := Finset.card_le_card hA
  rw [card_integerBox] at h
  exact_mod_cast h

def integerDot {d : ℕ} (x y : Point d) : ℤ := ∑ k, x k * y k

/-- The polarization identity used to apply Kitaoka's representation theorem. -/
theorem two_integerDot_sub {d : ℕ} (x y b : Point d) :
    2 * integerDot (x - b) (y - b) =
      squaredDistance x b + squaredDistance y b - squaredDistance x y := by
  unfold integerDot squaredDistance
  simp only [Pi.sub_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

@[simp] theorem integerDot_sub_self {d : ℕ} (x b : Point d) :
    integerDot (x - b) (x - b) = squaredDistance x b := by
  simp only [integerDot, squaredDistance, Pi.sub_apply, pow_two]

/-- All pairwise distance equations are equivalent to the anchored Gram equations. -/
theorem integerShape_iff_gram {K d : ℕ} (v z : Configuration K d)
    (n : ℤ) (b : Fin K) :
    IntegerShape v z n ↔ ∀ i j,
      integerDot (z i - z b) (z j - z b) =
        n * integerDot (v i - v b) (v j - v b) := by
  constructor
  · intro h i j
    have hz := two_integerDot_sub (z i) (z j) (z b)
    have hv := two_integerDot_sub (v i) (v j) (v b)
    rw [h i b, h j b, h i j] at hz
    nlinarith [congrArg (fun x : ℤ => n * x) hv]
  · intro h i j
    have hi := h i i
    have hj := h j j
    simp only [integerDot_sub_self] at hi hj
    have hij := h i j
    have hz := two_integerDot_sub (z i) (z j) (z b)
    have hv := two_integerDot_sub (v i) (v j) (v b)
    rw [hi, hj, hij] at hz
    nlinarith [congrArg (fun x : ℤ => n * x) hv]

end SimplexDensity
