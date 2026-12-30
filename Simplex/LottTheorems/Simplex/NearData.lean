import LottTheorems.Simplex.ClosePhase
import LottTheorems.Simplex.RealChartData

/-! The real and congruence conditions for comparison with a single exact target. -/
namespace LottTheorems.Simplex
open Finset Filter
noncomputable section

def scaledTarget {K d : ℕ} (Δ : Fin K → Point d) (n : ℕ) : EdgeTarget K :=
  fun e => (n:ℤ)*edgeDistance Δ e

def nearTuples {K d : ℕ} (N m : ℕ) (δ : ℝ) (v : EdgeTarget K) :
    Finset (Fin K → Point d) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin K => box d N)).filter
    (fun z => CloseTargets N m δ (edgeDistance z) v)

def NearCounts {K d : ℕ} (Δ : Fin K → Point d) : Prop :=
  ∃ B : ℕ, 1 < B ∧ ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ m : ℕ, 0 < m → ∀ δ : ℝ, 0 < δ → δ ≤ a →
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, |(n:ℝ)/(N:ℝ)^2 - (3:ℝ)/(2*(B:ℝ)^2)| ≤ a →
        c * (δ*(N:ℝ)^2/m)^(K.choose 2) * (N:ℝ)^(K*d - 2*K.choose 2) ≤
          ((nearTuples (d := d) N m δ (scaledTarget Δ n)).card : ℝ)

end
end LottTheorems.Simplex
