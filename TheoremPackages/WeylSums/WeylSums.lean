import OddPowers.ModernAdmissible
import OddPowers.VMVT
import CubicWeyl

/-! # Weyl bounds for monomials and cubic sums

Both monomial bounds use the approximation |α − a/q| ≤ 1/q².
The modern estimate uses the critical moment in degree k−1.
The classical differencing proof and its linear twist are credited in NOTICE.md.
-/

noncomputable section
open Finset CircleMethod OddPowers
namespace WeylSums

/-- Modern monomial estimate with no mean value assumption. -/
theorem modern {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P q : ℕ) (a : ℤ) (α : ℝ),
      1 ≤ P → 1 ≤ q → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2 →
      ‖∑ n ∈ Icc 1 P, stdExp (α * (n : ℝ)^k)‖ ≤ C * ((P : ℝ)^(1+ε) *
        ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ)/(P : ℝ)^k)^(1 / ((k : ℝ)*(k-1 : ℝ)))) := by
  have hd : 2 ≤ k - 1 := by omega
  have he := VMVT.twice_tri (k - 1)
  have h := Modern.from_mean hd he (VMVT.critical hd he)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega),
    Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at h
  exact h.2 ε hε

/-- Classical differencing estimate in the same normalization. -/
theorem differencing {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P q : ℕ) (a : ℤ) (α : ℝ),
      1 ≤ P → 1 ≤ q → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2 →
      ‖∑ n ∈ Icc 1 P, stdExp (α * (n : ℝ)^k)‖ ≤ C * ((P : ℝ)^(1+ε) *
        ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ)/(P : ℝ)^k)^((2 : ℝ)^(1-(k : ℝ)))) :=
  (classical_admissible hk).2 ε hε

alias cubic_linear := CircleMethod.cubicWeyl_with_linear_twist
alias cubic_real := CircleMethod.cubicWeyl_real_cutoff

end WeylSums
end

