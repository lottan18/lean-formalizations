import LottTheorems.Cubes.Main
import Mathlib.Topology.Instances.AddCircle.Defs

/-! # Theorem 1.1 and Corollary 1.2 in the notation of the manuscript

Fan, Lott, Magyar, Matolcsi and Ruzsa, *On the van der Corput property for
cubes*, arXiv:2611.05267v2, §1. The public statements below expand the
witness and the no-differences condition. In particular, the circle is
literally ℝ/ℤ and the differences are formed in ℤ.
-/

namespace LottTheorems.Cubes.Paper

/-- Equations (4) and (5) are independent of the chosen representative of θ. -/
theorem periodic (M : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) :
    Function.Periodic (cubePolynomial M a₀ a) 1 := by
  intro θ
  unfold cubePolynomial
  refine congrArg (a₀ + ·) (Finset.sum_congr rfl fun n _ => ?_)
  apply congrArg (a n * ·)
  rw [show 2 * Real.pi * (n : ℝ)^3 * (θ + 1) =
      2 * Real.pi * (n : ℝ)^3 * θ + ((n^3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact Real.cos_add_nat_mul_two_pi _ _

/-- Theorem 1.1. There is a single constant for every real X ≥ 1. -/
theorem theorem_1_1 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∃ (a₀ : ℝ) (a : ℕ → ℝ) (P : AddCircle (1 : ℝ) → ℝ),
        (∀ θ : ℝ, P θ =
          a₀ + ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * Real.cos (2 * Real.pi * (n : ℝ)^3 * θ)) ∧
        (∀ θ, 0 ≤ P θ) ∧ P 0 = 1 ∧ 0 ≤ a₀ ∧ a₀ ≤ C * X ^ (-(1/20 : ℝ) + ε) := by
  obtain ⟨C, hC, H⟩ := witnessEstimate ε hε
  refine ⟨C, hC, fun X hX => ?_⟩
  obtain ⟨a₀, a, h₀, hb, hp, hn⟩ := H X hX
  refine ⟨a₀, a, (periodic ⌊X⌋₊ a₀ a).lift, fun _ => rfl, ?_, hn, h₀, hb⟩
  intro θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact hp t

/-- The ordered-pair convention is equivalent to excluding both signs of a
nonzero integer cube. No natural-number subtraction is used. -/
theorem cubeDifferenceFree_iff (A : Finset ℕ) :
    CubeDifferenceFree A ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ n : ℤ, n ≠ 0 → (x : ℤ) - y ≠ n ^ 3 := by
  constructor
  · intro H x hx y hy n hn he
    rcases lt_or_gt_of_ne hn with h | h
    · apply H y hy x hx (-n).toNat (by omega)
      have ht : ((-n).toNat : ℤ) = -n := by omega
      have ht' : (y : ℤ) = x + ((-n).toNat : ℤ)^3 := by
        rw [ht]
        linarith
      exact_mod_cast ht'
    · apply H x hx y hy n.toNat (by omega)
      have ht : (n.toNat : ℤ) = n := by omega
      have ht' : (x : ℤ) = y + (n.toNat : ℤ)^3 := by
        rw [ht]
        linarith
      exact_mod_cast ht'
  · intro H x hx y hy n hn he
    apply H x hx y hy n (by omega)
    rw [he]
    push_cast
    ring

/-- Corollary 1.2, with the condition on differences expanded in ℤ. -/
theorem corollary_1_2 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ x ∈ A, ∀ y ∈ A, ∀ n : ℤ, n ≠ 0 → (x : ℤ) - y ≠ n ^ 3) →
      (A.card : ℝ) ≤ C * (N : ℝ) ^ ((59/60 : ℝ) + ε) := by
  obtain ⟨C, hC, H⟩ := differenceEstimate ε hε
  exact ⟨C, hC, fun N hN A hA he => H N hN A hA ((cubeDifferenceFree_iff A).mpr he)⟩

end LottTheorems.Cubes.Paper

#print axioms LottTheorems.Cubes.Paper.theorem_1_1
#print axioms LottTheorems.Cubes.Paper.corollary_1_2
