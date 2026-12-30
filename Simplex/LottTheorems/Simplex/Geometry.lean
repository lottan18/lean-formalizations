import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The lattice and the similarity relation of Lott–Magyar–Ponagandla, §1.
The parameter in the pairwise equations is the square of the similarity ratio. -/
namespace LottTheorems.Simplex

abbrev Point (d : ℕ) := Fin d → ℤ

noncomputable def box (d N : ℕ) : Finset (Point d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) N)

@[simp] theorem mem_box {d N : ℕ} {x : Point d} :
    x ∈ box d N ↔ ∀ j, 1 ≤ x j ∧ x j ≤ N := by
  simp [box, Fintype.mem_piFinset]

@[simp] theorem card_box (d N : ℕ) : (box d N).card = N^d := by
  simp [box, Fintype.card_piFinset, Int.card_Icc]

def sqDist {d : ℕ} (x y : Point d) : ℤ := ∑ j, (x j - y j)^2

theorem sqDist_nonneg {d : ℕ} (x y : Point d) : 0 ≤ sqDist x y :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

@[simp] theorem sqDist_self {d : ℕ} (x : Point d) : sqDist x x = 0 := by
  simp [sqDist]

theorem sqDist_comm {d : ℕ} (x y : Point d) : sqDist x y = sqDist y x := by
  unfold sqDist
  exact Finset.sum_congr rfl (fun j _ => by ring)

@[simp] theorem sqDist_eq_zero_iff {d : ℕ} {x y : Point d} : sqDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    apply funext
    intro j
    have hle : (x j - y j)^2 ≤ sqDist x y :=
      Finset.single_le_sum (f := fun i => (x i-y i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [h] at hle
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (le_antisymm hle (sq_nonneg _)))
  · rintro rfl
    exact sqDist_self _

def Nondegenerate {K d : ℕ} (Δ : Fin K → Point d) : Prop :=
  AffineIndependent ℝ (fun i j => (Δ i j : ℝ))

def HasSimilarCopy {K d : ℕ} (Δ : Fin K → Point d) (A : Finset (Point d)) : Prop :=
  ∃ z : Fin K → Point d, (∀ i, z i ∈ A) ∧ ∃ t : ℝ, 0 < t ∧
    ∀ i j, (sqDist (z i) (z j) : ℝ) = t * (sqDist (Δ i) (Δ j) : ℝ)

theorem HasSimilarCopy.mono {K d : ℕ} {Δ : Fin K → Point d} {A B : Finset (Point d)}
    (h : HasSimilarCopy Δ A) (hAB : A ⊆ B) : HasSimilarCopy Δ B := by
  obtain ⟨z, hz, ht⟩ := h
  exact ⟨z, fun i => hAB (hz i), ht⟩

def dilateTranslate {d : ℕ} (a : Point d) (q : ℤ) (x : Point d) : Point d :=
  fun j => a j + q * x j

theorem sqDist_dilateTranslate {d : ℕ} (a : Point d) (q : ℤ) (x y : Point d) :
    sqDist (dilateTranslate a q x) (dilateTranslate a q y) = q^2 * sqDist x y := by
  simp only [sqDist, dilateTranslate, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem HasSimilarCopy.dilateTranslate_image {K d : ℕ} {Δ : Fin K → Point d}
    {A : Finset (Point d)} (h : HasSimilarCopy Δ A) (a : Point d) {q : ℤ} (hq : q ≠ 0) :
    HasSimilarCopy Δ (A.image (dilateTranslate a q)) := by
  obtain ⟨z, hz, t, ht, he⟩ := h
  refine ⟨fun i => dilateTranslate a q (z i), fun i => Finset.mem_image_of_mem _ (hz i),
    (q : ℝ)^2 * t, mul_pos (sq_pos_of_ne_zero (by exact_mod_cast hq)) ht, ?_⟩
  intro i j
  rw [sqDist_dilateTranslate, Int.cast_mul, Int.cast_pow, he, mul_assoc]

/-- Theorem 1.1, with every constant outside the quantifiers over the box and the set. -/
def PowerSaving {K d : ℕ} (Δ : Fin K → Point d) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset (Point d),
    A ⊆ box d N → ¬ HasSimilarCopy Δ A → (A.card : ℝ) ≤ C * (N : ℝ)^((d : ℝ)-c)

end LottTheorems.Simplex
