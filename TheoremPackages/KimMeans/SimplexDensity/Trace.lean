import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import SimplexDensity.Fourier

/-!
# The integer combinatorics in the rectangular moment expansion

We index a trace cycle by `Fin (n + 1)`.  The first `n` successive
differences give the columns of `U`; subtracting the final point on the
other side gives the columns of `V`.  The cyclic constraint is exactly
`U * Vᵀ = 0`, and the original variables are recovered from `U`, `V`,
and two base points.
-/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace SimplexDensity.Trace

/-- Telescoping successive differences along the open part of a trace cycle. -/
theorem sum_differences {n : ℕ} (a : Fin (n + 1) → ℤ) :
    ∑ h : Fin n, (a h.castSucc - a h.succ) = a 0 - a (Fin.last n) := by
  have hfirst := Fin.sum_univ_succ a
  have hlast := Fin.sum_univ_castSucc a
  rw [Finset.sum_sub_distrib]
  linarith

/-- Subtracting the final `T` variable removes the closing edge of the cycle. -/
theorem cyclic_sum_eq {n : ℕ} (a b : Fin (n + 1) → ℤ) :
    (∑ h : Fin n, (a h.castSucc - a h.succ) * b h.castSucc) +
        (a (Fin.last n) - a 0) * b (Fin.last n) =
      ∑ h : Fin n, (a h.castSucc - a h.succ) * (b h.castSucc - b (Fin.last n)) := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_differences]
  ring

/-- Columns `z_S(h) - z_S(h+1)`. -/
def successiveDifferences {S : Type*} {n : ℕ} (a : Fin (n + 1) → S → ℤ) :
    Matrix S (Fin n) ℤ := fun i h => a h.castSucc i - a h.succ i

/-- Columns `z_T(h) - z_T(last)`. -/
def lastDifferences {T : Type*} {n : ℕ} (b : Fin (n + 1) → T → ℤ) :
    Matrix T (Fin n) ℤ := fun j h => b h.castSucc j - b (Fin.last n) j

/-- The matrix constraint imposed by integrating all crossing frequencies. -/
def cyclicConstraint {S T : Type*} {n : ℕ}
    (a : Fin (n + 1) → S → ℤ) (b : Fin (n + 1) → T → ℤ) : Matrix S T ℤ :=
  fun i j => (∑ h : Fin n, (a h.castSucc i - a h.succ i) * b h.castSucc j) +
    (a (Fin.last n) i - a 0 i) * b (Fin.last n) j

/-- The constraint from the trace expansion is the integer matrix product. -/
theorem cyclicConstraint_eq_mul_transpose {S T : Type*} {n : ℕ}
    (a : Fin (n + 1) → S → ℤ) (b : Fin (n + 1) → T → ℤ) :
    cyclicConstraint a b = successiveDifferences a * (lastDifferences b).transpose := by
  ext i j
  exact cyclic_sum_eq (fun h => a h i) (fun h => b h j)

theorem cyclicConstraint_zero_iff {S T : Type*} {n : ℕ}
    (a : Fin (n + 1) → S → ℤ) (b : Fin (n + 1) → T → ℤ) :
    cyclicConstraint a b = 0 ↔
      successiveDifferences a * (lastDifferences b).transpose = 0 := by
  rw [cyclicConstraint_eq_mul_transpose]

/-- An integer sequence is determined by its first term and successive differences. -/
theorem eq_of_first_and_differences {n : ℕ} {a b : Fin (n + 1) → ℤ}
    (hfirst : a 0 = b 0)
    (hd : ∀ h : Fin n, a h.castSucc - a h.succ = b h.castSucc - b h.succ) : a = b := by
  funext h
  induction h using Fin.induction with
  | zero => exact hfirst
  | succ h ih => linarith [hd h]

/-- Vector-valued reconstruction on the `S` side. -/
theorem eq_of_first_and_successiveDifferences {S : Type*} {n : ℕ}
    {a b : Fin (n + 1) → S → ℤ} (hfirst : a 0 = b 0)
    (hd : successiveDifferences a = successiveDifferences b) : a = b := by
  have hcoord : ∀ i, (fun h => a h i) = (fun h => b h i) := by
    intro i
    apply eq_of_first_and_differences (congrFun hfirst i)
    intro h
    exact congrFun (congrFun hd i) h
  funext h i
  exact congrFun (hcoord i) h

/-- Vector-valued reconstruction on the `T` side. -/
theorem eq_of_last_and_lastDifferences {T : Type*} {n : ℕ}
    {a b : Fin (n + 1) → T → ℤ} (hlast : a (Fin.last n) = b (Fin.last n))
    (hd : lastDifferences a = lastDifferences b) : a = b := by
  funext h i
  induction h using Fin.lastCases with
  | last => exact congrFun hlast i
  | cast h =>
      have hdiff := congrFun (congrFun hd i) h
      have hbase := congrFun hlast i
      dsimp [lastDifferences] at hdiff
      linarith

/-- The variables before the trace change of coordinates. -/
abbrev Variables (R s t n : ℕ) :=
  (Fin (n + 1) → Fin s → Fin R) × (Fin (n + 1) → Fin t → Fin R)

/-- Embed `Fin R` in the manuscript's interval `[R] = {1,...,R}`. -/
def coordinate {R : ℕ} (x : Fin R) : ℤ := (x.val : ℤ) + 1

theorem coordinate_injective {R : ℕ} : Function.Injective (@coordinate R) := by
  intro a b h
  apply Fin.ext
  dsimp [coordinate] at h
  omega

def integerS {R s t n : ℕ} (z : Variables R s t n) : Fin (n + 1) → Fin s → ℤ :=
  fun h i => coordinate (z.1 h i)

def integerT {R s t n : ℕ} (z : Variables R s t n) : Fin (n + 1) → Fin t → ℤ :=
  fun h j => coordinate (z.2 h j)

def differences {R s t n : ℕ} (z : Variables R s t n) :
    Matrix (Fin s) (Fin n) ℤ × Matrix (Fin t) (Fin n) ℤ :=
  (successiveDifferences (integerS z), lastDifferences (integerT z))

def basePoints {R s t n : ℕ} (z : Variables R s t n) :
    (Fin s → Fin R) × (Fin t → Fin R) := (z.1 0, z.2 (Fin.last n))

/-- The two difference matrices and two base points determine every trace variable. -/
theorem differences_basePoints_injective {R s t n : ℕ} :
    Function.Injective (fun z : Variables R s t n => (differences z, basePoints z)) := by
  intro a b h
  have hd : differences a = differences b := congrArg Prod.fst h
  have hb : basePoints a = basePoints b := congrArg Prod.snd h
  have hS : integerS a = integerS b := by
    apply eq_of_first_and_successiveDifferences
    · funext i
      exact congrArg coordinate (congrFun (congrArg Prod.fst hb) i)
    · exact congrArg Prod.fst hd
  have hT : integerT a = integerT b := by
    apply eq_of_last_and_lastDifferences
    · funext j
      exact congrArg coordinate (congrFun (congrArg Prod.snd hb) j)
    · exact congrArg Prod.snd hd
  apply Prod.ext
  · funext h i
    exact coordinate_injective (congrFun (congrFun hS h) i)
  · funext h j
    exact coordinate_injective (congrFun (congrFun hT h) j)

/-- Each fixed pair of integer matrices arises from at most `R^(s+t)` choices.
The two base points may reconstruct points outside the box, which only reduces
the number of choices. -/
theorem fiber_card_le (R s t n : ℕ)
    (U : Matrix (Fin s) (Fin n) ℤ) (V : Matrix (Fin t) (Fin n) ℤ) :
    Fintype.card {z : Variables R s t n // differences z = (U, V)} ≤ R ^ (s + t) := by
  let f : {z : Variables R s t n // differences z = (U, V)} →
      (Fin s → Fin R) × (Fin t → Fin R) := fun z => basePoints z.val
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply differences_basePoints_injective
    exact Prod.ext (a.property.trans b.property.symm) h
  have hcard := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod, Fintype.card_fun, ← pow_add] using hcard

/-- A difference of two coordinates in `[R]` belongs to `[-R,R]`. -/
theorem coordinate_difference_bounds {R : ℕ} (x y : Fin R) :
    -(R : ℤ) ≤ coordinate x - coordinate y ∧ coordinate x - coordinate y ≤ (R : ℤ) := by
  have hx := x.isLt
  have hy := y.isLt
  dsimp [coordinate]
  constructor <;> omega

/-- The finite interval of possible integer matrix entries. -/
abbrev BoundedEntry (R : ℕ) := {v : ℤ // v ∈ Finset.Icc (-(R : ℤ)) (R : ℤ)}

abbrev BoundedMatrix (R s n : ℕ) := Matrix (Fin s) (Fin n) (BoundedEntry R)

def integerMatrix {R s n : ℕ} (M : BoundedMatrix R s n) : Matrix (Fin s) (Fin n) ℤ :=
  fun i h => (M i h).val

def boundedDifferences {R s t n : ℕ} (z : Variables R s t n) :
    BoundedMatrix R s n × BoundedMatrix R t n :=
  (fun i h => ⟨coordinate (z.1 h.castSucc i) - coordinate (z.1 h.succ i),
    Finset.mem_Icc.mpr (coordinate_difference_bounds _ _)⟩,
   fun j h => ⟨coordinate (z.2 h.castSucc j) - coordinate (z.2 (Fin.last n) j),
    Finset.mem_Icc.mpr (coordinate_difference_bounds _ _)⟩)

/-- The pairs counted by the appendix's integer matrix orthogonality lemma. -/
abbrev OrthogonalPairs (R s t n : ℕ) :=
  {p : BoundedMatrix R s n × BoundedMatrix R t n //
    integerMatrix p.1 * (integerMatrix p.2).transpose = 0}

/-- The choices surviving frequency integration in the trace expansion. -/
abbrev Solutions (R s t n : ℕ) :=
  {z : Variables R s t n // cyclicConstraint (integerS z) (integerT z) = 0}

def orthogonalEncoding {R s t n : ℕ} (z : Solutions R s t n) :
    OrthogonalPairs R s t n × ((Fin s → Fin R) × (Fin t → Fin R)) :=
  (⟨boundedDifferences z.val, by
    exact (cyclicConstraint_zero_iff (integerS z.val) (integerT z.val)).mp z.property⟩,
   basePoints z.val)

/-- The full change of coordinates is injective, including the two base points. -/
theorem orthogonalEncoding_injective {R s t n : ℕ} :
    Function.Injective (@orthogonalEncoding R s t n) := by
  intro a b h
  have heq := congrArg
    (fun p : OrthogonalPairs R s t n × ((Fin s → Fin R) × (Fin t → Fin R)) =>
      ((integerMatrix p.1.val.1, integerMatrix p.1.val.2), p.2)) h
  apply Subtype.ext
  apply differences_basePoints_injective
  exact heq

def orthogonalPairCount (R s t n : ℕ) : ℕ := Fintype.card (OrthogonalPairs R s t n)

def traceSolutionCount (R s t n : ℕ) : ℕ := Fintype.card (Solutions R s t n)

/-- Exact counting reduction used for the rectangular high moment:
the number of trace solutions is at most `R^(s+t)` times the integer
matrix-orthogonality count. -/
theorem traceSolutionCount_le (R s t n : ℕ) :
    traceSolutionCount R s t n ≤ orthogonalPairCount R s t n * R ^ (s + t) := by
  have hcard := Fintype.card_le_of_injective (@orthogonalEncoding R s t n)
    orthogonalEncoding_injective
  simpa only [traceSolutionCount, orthogonalPairCount,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add] using hcard

/-- Frequencies in the expanded trace, indexed by the crossing edges. -/
def traceFrequency {R s t n : ℕ} (z : Variables R s t n) : Fin s × Fin t → ℤ :=
  fun p => cyclicConstraint (integerS z) (integerT z) p.1 p.2

theorem traceFrequency_zero_iff {R s t n : ℕ} (z : Variables R s t n) :
    traceFrequency z = 0 ↔ cyclicConstraint (integerS z) (integerT z) = 0 := by
  constructor
  · intro h
    ext i j
    exact congrFun h (i, j)
  · intro h
    funext p
    exact congrFun (congrFun h p.1) p.2

/-- The character sum obtained after expanding the rectangular trace. -/
def traceCharacterSum (R s t n : ℕ) (θ : UnitAddTorus (Fin s × Fin t)) : ℂ :=
  ∑ z : Variables R s t n, UnitAddTorus.mFourier (traceFrequency z) θ

/-- Frequency integration imposes precisely the integer matrix constraint. -/
theorem integral_traceCharacterSum (R s t n : ℕ) :
    (∫ θ : UnitAddTorus (Fin s × Fin t), traceCharacterSum R s t n θ
      ∂SimplexDensity.torusMeasure (Fin s × Fin t)) = (traceSolutionCount R s t n : ℂ) := by
  classical
  have h := SimplexDensity.finite_equation_count_integral
    (fun _ : Variables R s t n => (1 : ℂ)) traceFrequency
  simp only [one_mul] at h
  change (∫ θ : UnitAddTorus (Fin s × Fin t),
    ∑ z : Variables R s t n, UnitAddTorus.mFourier (traceFrequency z) θ
    ∂SimplexDensity.torusMeasure (Fin s × Fin t)) = _
  rw [← h]
  simp only [traceSolutionCount, Solutions, Fintype.card_subtype,
    ← traceFrequency_zero_iff]
  simp

/-- The bilinear rectangular kernel appearing before the trace expansion. -/
def rectangularKernel (R s t : ℕ) (θ : UnitAddTorus (Fin s × Fin t)) :
    Matrix (Fin s → Fin R) (Fin t → Fin R) ℂ :=
  fun a b => UnitAddTorus.mFourier (fun p => coordinate (a p.1) * coordinate (b p.2)) θ

/-- Expanding `K K*` produces the expected difference in the `S` coordinates. -/
theorem gram_entry (R s t : ℕ) (θ : UnitAddTorus (Fin s × Fin t))
    (a a' : Fin s → Fin R) :
    (rectangularKernel R s t θ * (rectangularKernel R s t θ).conjTranspose) a a' =
      ∑ b : Fin t → Fin R, UnitAddTorus.mFourier
        (fun p => (coordinate (a p.1) - coordinate (a' p.1)) * coordinate (b p.2)) θ := by
  classical
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [Matrix.conjTranspose_apply, rectangularKernel, Complex.star_def,
    ← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add]
  congr 2
  funext p
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

end SimplexDensity.Trace
