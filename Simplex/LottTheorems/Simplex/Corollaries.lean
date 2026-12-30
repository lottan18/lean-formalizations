import LottTheorems.Simplex.Continuous
import LottTheorems.Simplex.PrimeLattice

/-! Corollaries 1.2 and 1.3 with the simplex and dimension hypotheses of Theorem 1.1. -/
namespace LottTheorems.Simplex
open MeasureTheory Set

theorem nondegenerate_injective {K d : ℕ} {Δ : Fin K → Point d}
    (h : Nondegenerate Δ) : Function.Injective Δ := by
  intro i j hij
  apply h.injective
  exact congrArg (fun x : Point d => fun a => (x a : ℝ)) hij

/-- Corollary 1.3. The lattice hypothesis is exactly Theorem 1.1 for the fixed simplex. -/
theorem euclideanSimplex_of_powerSaving {K d : ℕ} (hK : 3 ≤ K)
    {Δ : Fin K → Point d} (hΔ : Nondegenerate Δ) (h : PowerSaving Δ) :
    ∃ b p : ℝ, 0 < b ∧ 0 < p ∧ ∀ (E : Set (RealPoint d)) (α : ℝ),
      MeasurableSet E → E ⊆ Icc (0 : RealPoint d) 1 → 0 < α → α ≤ volume.real E →
      ∃ (x : Euclid d) (U : Euclid d ≃ₗᵢ[ℝ] Euclid d) (scale : ℝ),
        b * α^p ≤ scale ∧ ∀ k, WithLp.ofLp (x + scale • U (latticeVector (Δ k))) ∈ E := by
  let i : Fin K := ⟨0,by omega⟩
  let j : Fin K := ⟨1,by omega⟩
  have hij : i ≠ j := fun e => by have := congrArg Fin.val e; simp [i,j] at this
  exact continuous_of_powerSaving (fun he => hij (nondegenerate_injective hΔ he)) h

end LottTheorems.Simplex
