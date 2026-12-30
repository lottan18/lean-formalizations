import LottTheorems.Simplex.KimStandard
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Covolume

/-! A height bound uniform over all covolume-one lattices. -/
noncomputable section
open MeasureTheory Module Metric SimplexDensity.LatticeGeometry
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {n : ℕ}

theorem large_ball (hn : 0 < n) :
    ∃ H : ℝ, 0 < H ∧ (2:ℝ≥0∞) ^ n < volume (ball (0 : Ambient n) H) := by
  let V := volume (ball (0 : Ambient n) 1)
  have hv : 0 < V := measure_ball_pos _ _ one_pos
  have hv' : V ≠ ∞ := measure_ball_lt_top.ne
  have hv₀ : 0 < V.toReal := ENNReal.toReal_pos hv.ne' hv'
  obtain ⟨H,hH⟩ := exists_gt (max 1 ((2:ℝ)^n / V.toReal))
  have h₁ : 1 < H := lt_of_le_of_lt (le_max_left _ _) hH
  have h₂ : (2:ℝ)^n / V.toReal < H := lt_of_le_of_lt (le_max_right _ _) hH
  have h₀ := zero_lt_one.trans h₁
  refine ⟨H,h₀,?_⟩
  rw [Measure.addHaar_ball_of_pos _ _ h₀,
    show finrank ℝ (Ambient n) = n from finrank_euclideanSpace_fin]
  have hp : H ≤ H^n := by
    simpa using pow_le_pow_right₀ h₁.le (show 1 ≤ n from hn)
  have ht := (div_lt_iff₀ hv₀).mp (lt_of_lt_of_le h₂ hp)
  have he := ENNReal.ofReal_lt_ofReal_iff (show 0 < H ^ n * V.toReal by positivity) |>.mpr ht
  rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hv',
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at he

theorem short_grid_vector (hn : 0 < n) :
    ∃ H : ℝ, 0 < H ∧ ∀ (L : Submodule ℤ (Ambient n)) [DiscreteTopology L] [IsZLattice ℝ L],
      ZLattice.covolume L = 1 → ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ < H := by
  obtain ⟨H,hH,hv⟩ := large_ball hn
  refine ⟨H,hH,?_⟩
  intro L _ _ hL
  let b := Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hf : IsAddFundamentalDomain L F volume := ZLattice.isAddFundamentalDomain b _
  have hvf : volume F = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hf] at hL
    change (volume F).toReal = 1 at hL
    have ht : volume F ≠ ∞ := by
      intro ht
      simp [ht] at hL
    simpa [ENNReal.ofReal_toReal ht] using congrArg ENNReal.ofReal hL
  have hs : ∀ x ∈ ball (0 : Ambient n) H, -x ∈ ball (0 : Ambient n) H := by
    intro x hx
    simpa only [mem_ball,dist_zero_right,norm_neg] using hx
  have hi : volume F * 2 ^ finrank ℝ (Ambient n) < volume (ball (0 : Ambient n) H) := by
    rw [hvf,one_mul,show finrank ℝ (Ambient n) = n from finrank_euclideanSpace_fin]
    exact hv
  have : Countable L.toAddSubgroup := b.equivFun.injective.countable
  have hh : IsAddFundamentalDomain L.toAddSubgroup F volume := hf
  obtain ⟨x,hx,hm⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    hh hs (convex_ball _ _) hi
  exact ⟨x.val,x.property,fun h => hx (Subtype.ext h),by simpa using hm⟩

end LottTheorems.Simplex.Kim
end
