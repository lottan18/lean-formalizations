import Progressions.TerminalFormsTests
import Progressions.PETBoundary
import Progressions.BoxEstimate
import Progressions.NarrowProof

/-! Repaired Corollary 3.1 and the prime lattice theorem, reduced to
one polynomial forms estimate. There are no separate assumptions on
the PET averages, concatenation or polynomial recurrence. -/

open Filter
noncomputable section
namespace Progressions
open Reference PET
variable {d k : ℕ} {T : Finset ℕ} {w A : ℝ} {χ : ℝ → ℝ}

theorem Rect.Estimate.moments (h : Rect.Estimate d T w χ)
    (hw : 0 < w) (hw' : w ≤ 1) (hc : ∀ x, |χ x| ≤ A) (P : Family d k) :
    MomentTests P T w χ := by
  obtain ⟨J,K,D,C,hfinite⟩ := Rect.finiteTests P (2*budgetSteps P) (budgetNodes P)
  obtain ⟨z,hz,hf⟩ := h J K D C
  refine ⟨min 1 z,by positivity,?_⟩
  intro u hu hu'
  obtain ⟨hu₁,huz⟩ := lt_min_iff.mp hu'
  filter_upwards [hf u hu huz,eventually_gt_atTop 0,
    boundary_majorant d (budgetNodes P) T hw hw' hu hu₁.le hc] with l hl hl' hbound
  intro ε he
  obtain ⟨δ,hd,hf'⟩ := hfinite ε he
  filter_upwards [hl δ hd,hbound ε he,modulus_gt hw,
    (size_large hw hw').eventually (Rect.length_order hl'),
    (size_large hw hw').eventually (eventually_gt_atTop 1)] with X hX hB hW hh hN
  intro inst b hb
  exact hf' hW hh.1 hh.2.1 hh.2.2 (hB b hb)
    (majorant_nonneg (primorial_pos _) hN hu b) (hX b hb)

theorem Rect.Estimate.pet (h : Rect.Estimate d T w χ)
    (hw : 0 < w) (hw' : w ≤ 1) (hc : ∀ x, |χ x| ≤ A)
    (hd : 0 < d) {P : Family d k} (hz : Vanishes P)
    (hg : generalPosition P) (hi : Function.Injective P) :
    PETBound P T w χ :=
  pet_of_moments hd hz hg hi hw hw' (h.moments hw hw' hc P)

theorem Lattice.of_forms (hc : Cutoff χ) (hb : ∀ x, |χ x| ≤ A)
    (h : ∀ d : ℕ, 0 < d → Rect.Estimate d {0} (1/10) χ) : latticeTheorem := by
  apply Repair.theorem_1 PSZ.polynomial_grid
  intro d hd k P hP hg hi
  have hw : (0:ℝ) < 1/10 := by norm_num
  have hw' : (1:ℝ)/10 ≤ 1 := by norm_num
  exact BoundedSplit.combine hd hg hw hw' (by norm_num) hc
    ((h d hd).pet hw hw' hb hd hP hg hi) ((h d hd).boxes hw hw')

end Progressions
