import LottTheorems.Simplex.KimFinite
import LottTheorems.Simplex.KimNormalizationFrameLine

/-! Finite-volume fundamental domains in all positive dimensions. -/
noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim

theorem exists_domain {n : ℕ} (hn : 0 < n) : Nonempty (Domain n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨D,hd,td,hp⟩ := exists_kimDomain (1+m)
    refine ⟨⟨D,hd,td,hp,?_⟩⟩
    by_cases hm : m = 0
    · subst m
      exact finite_one D
    obtain ⟨V⟩ := ih m (by omega) (by omega)
    obtain ⟨H,hH,hv⟩ := short_grid_vector hn
    apply finite_step (by omega) V hd td hH.le
    intro x
    obtain ⟨v,hv',hne,hl⟩ := hv (frameGrid x) (frameGrid_covolume x)
    obtain ⟨L,hL⟩ := exists_short_line x hv' hne
    have hi := ENNReal.le_tsum (f := fun B : QuotientLattices (1+m) 1 =>
      if kimHeight B.val x ≤ H then (1:ℝ≥0∞) else 0) L
    rw [if_pos (hL.trans hl.le)] at hi
    exact hi

end LottTheorems.Simplex.Kim
end
