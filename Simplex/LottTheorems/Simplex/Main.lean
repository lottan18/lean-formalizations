import LottTheorems.Simplex.Pointwise
import LottTheorems.Simplex.Formulations

/-! Lott, Magyar and Ponagandla, arXiv:2609.13126v4.
Lattice, prime-lattice and Euclidean conclusions with explicit quantifiers. -/
namespace LottTheorems.Simplex
open Set MeasureTheory

/-- Theorem 1.1. The finite flag count and full-box lower bound are internal. -/
theorem theorem_1_1 {K d : ℕ} {Δ : Fin K → Point d} (hK : 3 ≤ K)
    (hd : 4*K+4 ≤ d) (hΔ : Nondegenerate Δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset (Point d),
      A ⊆ box d N → ¬HasSimilarCopy Δ A → (A.card:ℝ) ≤ C*(N:ℝ)^((d:ℝ)-c) :=
  powerSaving_paper hK hd hΔ

/-- Corollary 1.2. The prime counting function counts primes up to and including N. -/
theorem corollary_1_2 {K d : ℕ} {Δ : Fin K → Point d} (hK : 3 ≤ K)
    (hd : 4*K+4 ≤ d) (hΔ : Nondegenerate Δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset (Point d),
      A ⊆ box d N → (∀ x ∈ A, ∀ j, (x j).toNat.Prime) → ¬HasSimilarCopy Δ A →
      (A.card:ℝ) ≤ C * (N.primeCounting:ℝ)^d * (N:ℝ)^(-c) :=
  primeLattice_of_powerSaving (by omega) (theorem_1_1 hK hd hΔ)

/-- Corollary 1.3. Null measurability for volume includes all Lebesgue measurable sets. -/
theorem corollary_1_3 {K d : ℕ} {Δ : Fin K → Point d} (hK : 3 ≤ K)
    (hd : 4*K+4 ≤ d) (hΔ : Nondegenerate Δ) :
    ∃ b p : ℝ, 0 < b ∧ 0 < p ∧ ∀ (E : Set (RealPoint d)) (α : ℝ),
      NullMeasurableSet E volume → E ⊆ Icc (0 : RealPoint d) 1 → 0 < α → α ≤ volume.real E →
      ∃ (x : Euclid d) (U : Euclid d ≃ₗᵢ[ℝ] Euclid d) (scale : ℝ),
        b * α^p ≤ scale ∧ ∀ i, WithLp.ofLp (x + scale • U (latticeVector (Δ i))) ∈ E :=
  measurableSimplex_of_powerSaving hK hΔ (theorem_1_1 hK hd hΔ)

/-- The density formulation stated after the prime-lattice corollary. -/
theorem density_threshold {K d : ℕ} {Δ : Fin K → Point d} (hK : 3 ≤ K)
    (hd : 4*K+4 ≤ d) (hΔ : Nondegenerate Δ) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ (N : ℕ) (A : Finset (Point d)) (α : ℝ),
      0 < N → A ⊆ box d N → 0 < α → α*(N:ℝ)^d ≤ A.card →
      C*α^(-p) ≤ (N:ℝ) → HasSimilarCopy Δ A :=
  density_threshold_of_powerSaving (theorem_1_1 hK hd hΔ)

end LottTheorems.Simplex
