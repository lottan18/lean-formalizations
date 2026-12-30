import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extraction of a single crossing edge

The pointwise inequality (7.4) uses the exact fractional cover identity for a
fixed edge, the operator norm domination on the cuts it crosses, and the
unit upper bound on the other normalized cut norms.
-/

namespace LottTheorems.Simplex
open Finset

/-- Pointwise edge extraction for the finite family of balanced cuts.
The set A consists of the cuts crossed by the edge in question. -/
theorem extract_fractional_cut_edge {J : Type*} [Fintype J] [DecidableEq J]
    (A : Finset J) (w m : J → ℝ) (u γ τ b : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hcover : ∑ j ∈ A, w j = 1)
    (hm0 : ∀ j, 0 ≤ m j) (hm1 : ∀ j, m j ≤ 1)
    (hu : 0 ≤ u) (hc : ∀ j ∈ A, m j ≤ u)
    (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hτ : b + 2*γ ≤ 2*τ) :
    ∏ j, (m j)^(2*τ*w j) ≤ u^(2*γ) * ∏ j, (m j)^(b*w j) := by
  classical
  let v (j : J) := if j ∈ A then u^(2*γ*w j) else 1
  have heach (j : J) : (m j)^(2*τ*w j) ≤ v j * (m j)^(b*w j) := by
    have hh : (m j)^(2*τ*w j) ≤ (m j)^((b+2*γ)*w j) :=
      Real.rpow_le_rpow_of_exponent_ge' (hm0 j) (hm1 j) (mul_nonneg (by linarith) (hw j))
        (mul_le_mul_of_nonneg_right hτ (hw j))
    have heq : (m j)^((b+2*γ)*w j) = (m j)^(2*γ*w j) * (m j)^(b*w j) := by
      rw [add_mul, Real.rpow_add_of_nonneg (hm0 j) (mul_nonneg hb (hw j))
        (mul_nonneg (by linarith) (hw j))]
      exact mul_comm _ _
    rw [heq] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hm0 j) _)
    by_cases hj : j ∈ A
    · simpa [v, hj] using Real.rpow_le_rpow (hm0 j) (hc j hj) (mul_nonneg (by linarith) (hw j) : 0 ≤ 2*γ*w j)
    · simpa [v,hj] using Real.rpow_le_one (hm0 j) (hm1 j) (mul_nonneg (by linarith) (hw j) : 0 ≤ 2*γ*w j)
  have hprod : ∏ j, v j = u^(2*γ) := by
    calc
      _ = ∏ j ∈ A, u^(2*γ*w j) := Finset.prod_ite_mem_eq A (fun j ↦ u^(2*γ*w j))
      _ = u^(∑ j ∈ A, 2*γ*w j) := (Real.rpow_sum_of_nonneg hu (fun j _ ↦ mul_nonneg (by linarith) (hw j))).symm
      _ = _ := by rw [← Finset.mul_sum, hcover, mul_one]
  exact (Finset.prod_le_prod (fun j _ ↦ Real.rpow_nonneg (hm0 j) _) (fun j _ ↦ heach j)).trans_eq
    (by rw [Finset.prod_mul_distrib,hprod])

end LottTheorems.Simplex
