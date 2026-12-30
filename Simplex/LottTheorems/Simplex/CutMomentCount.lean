import LottTheorems.Simplex.MatrixBox
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! The integer change of variables from cyclic paths in the trace expansion
to the orthogonal matrix pairs of Lemma B.1 (§6.4). -/

namespace LottTheorems.Simplex
noncomputable section
open Finset Fintype
open scoped Classical

/-- The n+1 cyclic row positions, each with s vertex coordinates in [P]. -/
abbrev CutPaths (s n P : ℕ) := Fin (n+1) → Fin s → Fin P

/-- Successive differences of the S coordinates, omitting the closing edge. -/
def cutPathU {s n P : ℕ} (x : CutPaths s n P) (i : Fin s) (k : Fin n) : ℤ :=
  ((x k.castSucc i).val : ℤ) - (x k.succ i).val

/-- The T coordinates relative to the final T position. -/
def cutPathV {t n P : ℕ} (y : CutPaths t n P) (j : Fin t) (k : Fin n) : ℤ :=
  ((y k.castSucc j).val : ℤ) - (y (Fin.last n) j).val

theorem cutPathU_mem {s n P : ℕ} (x : CutPaths s n P) :
    cutPathU x ∈ integerMatrixBox s n P := by
  simp only [integerMatrixBox, Fintype.mem_piFinset, mem_Icc]
  intro i k
  dsimp [cutPathU]
  have h := (x k.castSucc i).isLt
  have h' := (x k.succ i).isLt
  omega

theorem cutPathV_mem {t n P : ℕ} (y : CutPaths t n P) :
    cutPathV y ∈ integerMatrixBox t n P := by
  simp only [integerMatrixBox, Fintype.mem_piFinset, mem_Icc]
  intro j k
  dsimp [cutPathV]
  have h := (y k.castSucc j).isLt
  have h' := (y (Fin.last n) j).isLt
  omega

/-- Row differences and the initial position uniquely determine the row path. -/
theorem cutPathU_injective {s n P : ℕ} {x x' : CutPaths s n P}
    (h0 : x 0 = x' 0) (h : cutPathU x = cutPathU x') : x = x' := by
  funext k i
  induction k using Fin.induction with
  | zero => exact congrFun h0 i
  | succ k ih =>
    have hh := congrFun (congrFun h i) k
    simp only [cutPathU, ih] at hh
    apply Fin.ext
    omega

/-- Relative coordinates and the final position determine the column path. -/
theorem cutPathV_injective {t n P : ℕ} {y y' : CutPaths t n P}
    (hl : y (Fin.last n) = y' (Fin.last n)) (h : cutPathV y = cutPathV y') : y = y' := by
  funext k j
  refine Fin.lastCases (congrFun hl j) (fun k => ?_) k
  have hh := congrFun (congrFun h j) k
  simp only [cutPathV, hl] at hh
  apply Fin.ext
  omega

/-- Frequency of a crossing edge in a term of the trace, including the
closing edge from the last row position to the initial one. -/
def cutLoopFrequency {s t n P : ℕ} (x : CutPaths s n P) (y : CutPaths t n P)
    (i : Fin s) (j : Fin t) : ℤ :=
  (∑ k : Fin n, cutPathU x i k * ((y k.castSucc j).val + 1)) +
    (((x (Fin.last n) i).val : ℤ) - (x 0 i).val) * ((y (Fin.last n) j).val + 1)

/-- The cyclic cross-frequency vanishes exactly when the corresponding
rows of U and V have dot product zero. -/
theorem cutLoopFrequency_eq_dot {s t n P : ℕ} (x : CutPaths s n P) (y : CutPaths t n P)
    (i : Fin s) (j : Fin t) : cutLoopFrequency x y i j = latticeDot (cutPathU x i) (cutPathV y j) := by
  have ht : (∑ k : Fin n, cutPathU x i k) = ((x 0 i).val : ℤ) - (x (Fin.last n) i).val := by
    have h1 := Fin.sum_univ_succ (fun k : Fin (n+1) => ((x k i).val : ℤ))
    have h2 := Fin.sum_univ_castSucc (fun k : Fin (n+1) => ((x k i).val : ℤ))
    simp only [cutPathU, Finset.sum_sub_distrib]
    omega
  unfold cutLoopFrequency latticeDot cutPathV
  simp_rw [mul_add, mul_one, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [ht]
  ring

/-- The trace solutions encode injectively as a choice of two anchors and
one of the row-orthogonal matrix pairs in the manuscript's integer box. -/
theorem card_cutLoopSolutions_le (s t n P : ℕ) :
    (Finset.univ.filter (fun z : CutPaths s n P × CutPaths t n P =>
      ∀ i j, cutLoopFrequency z.1 z.2 i j = 0)).card ≤
        P ^ (s+t) * (orthogonalMatrixPairs s t n P).card := by
  let anchor : Finset ((Fin s → Fin P) × (Fin t → Fin P)) := Finset.univ
  let f (z : CutPaths s n P × CutPaths t n P) :=
    ((z.1 0, z.2 (Fin.last n)), (cutPathU z.1, cutPathV z.2))
  have hi : Function.Injective f := by
    intro z z' h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    exact Prod.ext (cutPathU_injective (congrArg Prod.fst ha) (congrArg Prod.fst hb))
      (cutPathV_injective (congrArg Prod.snd ha) (congrArg Prod.snd hb))
  have H : ((Finset.univ.filter fun z : CutPaths s n P × CutPaths t n P =>
      ∀ i j, cutLoopFrequency z.1 z.2 i j = 0).image f) ⊆ anchor.product (orthogonalMatrixPairs s t n P) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    refine mem_product.mpr ⟨Finset.mem_univ _, mem_filter.mpr ⟨mem_product.mpr
      ⟨cutPathU_mem _, cutPathV_mem _⟩, ?_⟩⟩
    simpa only [cutLoopFrequency_eq_dot] using (Finset.mem_filter.mp hz).2
  have hc := Finset.card_le_card H
  simpa [Finset.card_image_of_injective _ hi, anchor, Fintype.card_fun, pow_add] using hc

end
end LottTheorems.Simplex
