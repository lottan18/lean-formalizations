import Progressions.PrimeSectionTwo
import Progressions.BadPrimeCore
import Progressions.SieveAsymptotic
import Progressions.SelbergEstimate
import Progressions.CommonForms

/-! Theorem 1 of Lott–Magyar–Petridis–Pintz, arXiv:2504.14424v1.
The exponent in the upper bound for y precedes the density. -/

open Filter
noncomputable section
namespace Progressions
namespace Selberg

theorem scalar_estimate {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) : MainEstimate w χ := by
  apply main_of_limit hw hw'
  intro u hu
  have hc : ∀ᶠ X in atTop, Continuous (pairAt w u X) := by
    filter_upwards [(range_grows hw hw' hu).eventually (eventually_gt_atTop 1)] with X hX
    exact windowCore_continuous hX _
  obtain ⟨A,_,ha⟩ := windowCore_bound hw hw' hu
  exact component_bounds hc ha (windowCore_limit hw hw' hu)

/-- The rectangular, cyclic estimate with a fixed normalized smooth cutoff. -/
theorem polynomial_forms {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (d : ℕ) :
    Rect.Estimate d {0} w χ := by
  obtain ⟨A,hA⟩ := bounded
  exact main_estimate (scalar_estimate hw hw') hw hw' cutoff hA d

end Selberg

namespace Lattice
open Selberg Reference

/-- The small-norm implication of Corollary 3.1 at the separated lengths. -/
theorem von_neumann : latticePET χ := by
  obtain ⟨A,hA⟩ := bounded
  intro d hd k P hz hg hi
  have hw : (0:ℝ) < 1/10 := by norm_num
  have hw' : (1:ℝ)/10 ≤ 1 := by norm_num
  exact (polynomial_forms hw hw' d).pet hw hw' hA hd hz hg hi

/-- The repaired box estimates use only bounded concatenation on the
terminal directions. Both the order and the sieve scale are fixed before δ. -/
theorem boxes : BoxEstimates := by
  intro d hd k P hz hg hi
  have hw : (0:ℝ) < 1/10 := by norm_num
  have hw' : (1:ℝ)/10 ≤ 1 := by norm_num
  exact Repair.boxes hw hw' (BoundedSplit.combine hd hg hw hw' (by norm_num)
    cutoff (von_neumann d hd k P hz hg hi) ((polynomial_forms hw hw' d).boxes hw hw'))

/-- Every dense subset of the prime lattice contains the prescribed
configuration with positive step below a fixed power of the logarithm. -/
theorem theorem_1 : latticeTheorem :=
  from_section_two PSZ.polynomial_grid boxes

end Lattice
end Progressions
