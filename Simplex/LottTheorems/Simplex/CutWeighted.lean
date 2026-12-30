import LottTheorems.Simplex.Cut

/-! Weighted form of the finite cut reduction (Lemma 6.1). A general finite
counting measure assigns an arbitrary nonnegative mass to each point. -/

noncomputable section
open scoped Classical
open Finset Fintype

namespace LottTheorems.Simplex

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The ℓ² norm with respect to the atomic mass m. -/
def weightedCutL2 (m : X → NNReal) (f : X → ℂ) : ℝ :=
  cutL2 (fun x => (Real.sqrt (m x) : ℂ) * f x)

/-- The matrix of the weighted integral operator in the counting-measure
coordinates obtained by multiplying by the square roots of the masses. -/
def weightedCutKernel (m : X → NNReal) (n : Y → NNReal) (K : Matrix X Y ℂ) : Matrix X Y ℂ :=
  fun x y => (Real.sqrt (m x) : ℂ) * K x y * (Real.sqrt (n y) : ℂ)

theorem weighted_cut_reduction (m : X → NNReal) (n : Y → NNReal) (K : Matrix X Y ℂ)
    (u f : X → ℂ) (v g : Y → ℂ) (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ y, ‖v y‖ = 1) :
    ‖∑ x, ((m x : ℝ) : ℂ) * (u x * f x) *
        ∑ y, ((n y : ℝ) : ℂ) * K x y * (v y * g y)‖ ≤
      cutOpNorm (weightedCutKernel m n K) * weightedCutL2 m f * weightedCutL2 n g := by
  have hs (a : NNReal) : (Real.sqrt (a : ℝ) : ℂ)^2 = (a : ℝ) := by
    exact_mod_cast Real.sq_sqrt a.coe_nonneg
  apply le_of_eq_of_le _ (cut_reduction (weightedCutKernel m n K) u
    (fun x => (Real.sqrt (m x) : ℂ) * f x) v (fun y => (Real.sqrt (n y) : ℂ) * g y) hu hv)
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.mul_sum, weightedCutKernel]
  apply Finset.sum_congr rfl
  intro y _
  rw [← hs (m x), ← hs (n y)]
  ring

end LottTheorems.Simplex
