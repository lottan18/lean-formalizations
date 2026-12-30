import Early.RamseyDiagonal
import Early.RamseyTwo
import Early.RamseyWaste
import Early.RamseyTransfer

/-! # The pigeonhole principle and multicolor Ramsey numbers
Balaji, Lamb, Lott, Patel, Rice, Singh and Ward, arXiv:2108.08410v2.

Each state coordinate is kᵢ−2. Thus the diagonal state has d = k−2.
The actual Ramsey number is `R`, the two recursively computed quantities
are `mainTerm` and `waste`, and `diagonalCoeff r d` is (rd)!/(d!)^r.

* RamseyNumbers, RamseyAccount, RamseySymmetry and RamseyTwo give
  the recursion, boundary values and invariance in §§2 and 3.
* RamseyPair and RamseyMainBound implement the two largest coordinates
  argument of §4. RamseyFormula and RamseyDiagonal count paths for
  Theorem 3.4. RamseyClosed evaluates the normalized main term directly.
* RamseyRewards, RamseyCount and RamseyAccumulation separate the
  contributions in (6) from the initial accumulation in Theorem 3.7.
  RamseyExplicit records the indexing correction for Theorem 1.3.
* RamseyTelescoping sums (7) exactly. This finite calculation replaces
  the Stirling and Riemann sum estimates in the proof of Theorem 3.8.
  RamseyTransfer propagates the triangle estimate in §7.
-/
noncomputable section
open Finset
namespace Early.Ramsey

/-- The example in §2, using the two contributions 4 and 12 to the waste. -/
theorem example_2_7 : number 3 4 (by decide) ≤ 272 := by
  have hm : mainTerm (diag 3 2) = 288 := by
    rw [main_closed,ratio_diag_eq (by decide),C_diag]
    norm_num [diagonalCoeff,fact,Nat.factorial]
  have hw := theorem_3_7 (by decide : 2 ≤ 3) 0
  norm_num [prize_three,partialE,sum_range_succ,multiplicity,branchPaths,fact,Nat.factorial] at hw
  have hh := proposition_3_2 (diag 3 2)
  rw [hm,R_diag] at hh
  have he : (number 3 4 (by decide):ℝ) ≤ 272 := by linarith
  exact_mod_cast he

/-- Both assertions in Theorem 1.3. -/
theorem theorem_1_3 :
    (∀ r : ℕ, 2 ≤ r → (number r 4 (by decide):ℝ) ≤
      fact (2*r)/2^r * (10/3 - 2*((r:ℝ)-2)/((2*r-1)*(2*r-3)))) ∧
    DiagonalUpper 2 ((3+Real.exp 1)/2) :=
  ⟨fun _ hr => theorem_1_3_explicit hr,corollary_3_9 (by decide)⟩

end Early.Ramsey
