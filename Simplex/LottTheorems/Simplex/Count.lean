import LottTheorems.Simplex.Geometry
import Mathlib.Data.Fintype.BigOperators

/-! # The multilinear configuration count in §4.1
Lott–Magyar–Ponagandla, arXiv:2609.13126v4. The sharp scale window has
exactly R² integer parameters, each carrying the same weight R⁻².
-/
namespace LottTheorems.Simplex
noncomputable section
open Finset

/-- Ordered configurations in the box at the single squared scale n. -/
def configurationTuples {K d : ℕ} (Δ : Fin K → Point d) (N n : ℕ) :
    Finset (Fin K → Point d) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin K => box d N)).filter (fun z =>
    ∀ i j, sqDist (z i) (z j) = (n : ℤ)*sqDist (Δ i) (Δ j))

theorem mem_configurationTuples {K d N n : ℕ} {Δ z : Fin K → Point d} :
    z ∈ configurationTuples Δ N n ↔ (∀ i, z i ∈ box d N) ∧
      (∀ i j, sqDist (z i) (z j) = (n : ℤ)*sqDist (Δ i) (Δ j)) := by
  classical
  simp only [configurationTuples, mem_filter, Fintype.mem_piFinset]

/-- The paper's multilinear count Λ_N at the chosen dyadic radius R. -/
def weightedCount {K d : ℕ} (Δ : Fin K → Point d) (N R : ℕ)
    (F : Fin K → Point d → ℝ) : ℝ :=
  (∑ n ∈ Ico (R^2) (2*R^2), ∑ z ∈ configurationTuples Δ N n, ∏ i, F i (z i)) / (R:ℝ)^2

/-- With unit vertex weights the inner sum is the configuration cardinality. -/
theorem weightedCount_one {K d : ℕ} (Δ : Fin K → Point d) (N R : ℕ) :
    weightedCount Δ N R (fun _ _ => 1) =
      (∑ n ∈ Ico (R^2) (2*R^2), ((configurationTuples Δ N n).card : ℝ)) / (R:ℝ)^2 := by
  simp [weightedCount]

end
end LottTheorems.Simplex
