import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Gram representation count in Lemma 5.1

Lott–Magyar–Ponagandla, arXiv:2609.13126v4, §5. The arithmetic input
is Kitaoka's representation estimate (TIFR Lectures 77, Theorems A–C),
as quoted in Magyar, Duke Math. J. 146 (2009), (2.16) and (3.10).
-/
namespace LottTheorems.Simplex
noncomputable section
open Finset

/-- The integer scalar product on the lattice. -/
def latticeDot {d : ℕ} (x y : Fin d → ℤ) : ℤ := ∑ t, x t * y t

/-- The squared distance between two lattice points in dot product form. -/
def latticeDistanceSq {d : ℕ} (x y : Fin d → ℤ) : ℤ := latticeDot (x-y) (x-y)

private theorem dot_polar {d : ℕ} (x y : Fin d → ℤ) :
    latticeDistanceSq x y = latticeDot x x + latticeDot y y - 2 * latticeDot x y := by
  simp only [latticeDistanceSq, latticeDot, Pi.sub_apply, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Rows are the displacement vectors from the zero vertex. -/
def GramRepresentation {d k : ℕ} (Δ m : Fin k → Fin d → ℤ) (n : ℕ) : Prop :=
  ∀ i j, latticeDot (m i) (m j) = (n : ℤ) * latticeDot (Δ i) (Δ j)

/-- The equations for the edges to the origin and all the remaining edges. -/
def AnchoredEdgeEquations {d k : ℕ} (Δ m : Fin k → Fin d → ℤ) (n : ℕ) : Prop :=
  (∀ i, latticeDot (m i) (m i) = (n : ℤ) * latticeDot (Δ i) (Δ i)) ∧
  (∀ i j, latticeDistanceSq (m i) (m j) = (n : ℤ) * latticeDistanceSq (Δ i) (Δ j))

/-- The complete set of distance constraints in Lemma 5.1 is the Gram matrix equation. -/
theorem gramRepresentation_iff_edges {d k n : ℕ} (Δ m : Fin k → Fin d → ℤ) :
    GramRepresentation Δ m n ↔ AnchoredEdgeEquations Δ m n := by
  constructor
  · intro h
    refine ⟨fun i => h i i, fun i j => ?_⟩
    rw [dot_polar, dot_polar, h i i, h j j, h i j]
    ring
  · rintro ⟨hD,hE⟩ i j
    have h := hE i j
    rw [dot_polar, dot_polar, hD i, hD j] at h
    linarith only [h]

/-- The number of integral representations of n times the given Gram matrix. -/
def gramRepresentationCount {d k : ℕ} (Δ : Fin k → Fin d → ℤ) (n : ℕ) : ℕ :=
  Nat.card {m : Fin k → Fin d → ℤ // GramRepresentation Δ m n}

private theorem coord_sq_le_dot {d : ℕ} (x : Fin d → ℤ) (t : Fin d) :
    (x t)^2 ≤ latticeDot x x := by
  simpa only [latticeDot, sq] using
    (single_le_sum (fun i (_ : i ∈ (univ : Finset (Fin d))) => mul_self_nonneg (x i)) (mem_univ t))

/-- Each Gram representation in the dyadic window lies in the required displacement box. -/
theorem gramRepresentation_coord_bound {d k n R D : ℕ} {Δ m : Fin k → Fin d → ℤ}
    (h : GramRepresentation Δ m n) (hn : n < 2*R^2)
    (hD : ∀ i, 2*latticeDot (Δ i) (Δ i) ≤ (D : ℤ)^2) (i : Fin k) (t : Fin d) :
    -((D : ℤ)*R) ≤ m i t ∧ m i t ≤ (D : ℤ)*R := by
  have hmn := coord_sq_le_dot (m i) t
  rw [h i i] at hmn
  have hpos : 0 ≤ latticeDot (Δ i) (Δ i) :=
    Finset.sum_nonneg fun a _ => mul_self_nonneg (Δ i a)
  have hn' : (n : ℤ) ≤ 2*(R : ℤ)^2 := by exact_mod_cast hn.le
  have hmul := mul_le_mul_of_nonneg_right hn' hpos
  have hds := mul_le_mul_of_nonneg_left (hD i) (sq_nonneg (R : ℤ))
  have hsq : (m i t)^2 ≤ ((D : ℤ)*R)^2 := by nlinarith only [hmn, hmul, hds]
  have hp : 0 ≤ (D : ℤ)*R := by positivity
  exact abs_le_of_sq_le_sq' hsq hp

/-- The diameter parameter can be fixed independently of the scale. -/
theorem exists_gramDiameter {d k : ℕ} (Δ : Fin k → Fin d → ℤ) :
    ∃ D : ℕ, ∀ i, 2*latticeDot (Δ i) (Δ i) ≤ (D : ℤ)^2 := by
  let S := ∑ i, (2 * latticeDot (Δ i) (Δ i)).natAbs
  refine ⟨S+1, fun i => ?_⟩
  have h := Finset.single_le_sum (fun j (_ : j ∈ (univ : Finset (Fin k))) =>
    Nat.zero_le (2*latticeDot (Δ j) (Δ j)).natAbs) (mem_univ i)
  change _ ≤ S at h
  have ha : 2*latticeDot (Δ i) (Δ i) ≤ ((2*latticeDot (Δ i) (Δ i)).natAbs : ℤ) :=
    Int.le_natAbs
  have hs : ((2*latticeDot (Δ i) (Δ i)).natAbs : ℤ) ≤ (S : ℤ) := by exact_mod_cast h
  push_cast
  nlinarith [sq_nonneg (S:ℤ)]

/-- A Gram representation set is finite at every integral scale. -/
instance finiteGramRepresentation {d k : ℕ} (Δ : Fin k → Fin d → ℤ) (n : ℕ) :
    Finite {m : Fin k → Fin d → ℤ // GramRepresentation Δ m n} := by
  classical
  obtain ⟨D,hD⟩ := exists_gramDiameter Δ
  let R := n+1
  have hn : n < 2*R^2 := by dsimp [R]; nlinarith [Nat.zero_le (n^2)]
  let B := Fintype.piFinset (fun _ : Fin k => Fintype.piFinset
    (fun _ : Fin d => Icc (-((D:ℤ)*R)) ((D:ℤ)*R)))
  let f (m : {m : Fin k → Fin d → ℤ // GramRepresentation Δ m n}) : ↑B :=
    ⟨m.val,Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun t =>
      mem_Icc.mpr (gramRepresentation_coord_bound m.property hn hD i t)⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext (congrArg (fun z : ↑B => z.val) h))

/-- At square scales, integer dilation gives a representation without an arithmetic estimate. -/
theorem gramRepresentationCount_square_pos {d k : ℕ} (Δ : Fin k → Fin d → ℤ) (r : ℕ) :
    0 < gramRepresentationCount Δ (r^2) := by
  let m (i : Fin k) (t : Fin d) := (r:ℤ)*Δ i t
  have hm : GramRepresentation Δ m (r^2) := by
    intro i j
    simp only [latticeDot,m, Nat.cast_pow, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  let : Nonempty {u // GramRepresentation Δ u (r^2)} := ⟨⟨m,hm⟩⟩
  exact Nat.card_pos

end
end LottTheorems.Simplex
