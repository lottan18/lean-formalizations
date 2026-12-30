import LottTheorems.Simplex.KimRankStep
import LottTheorems.Simplex.KimCounting

/-! From the mean for lines to all proper ranks, and then to two-step flags. -/
noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {n b r s k : ℕ}

theorem mean_induction (base : ∀ {m : ℕ}, 1 < m → ∀ U : Domain m, Mean U 1)
    (hb : 0 < b) (hn : b < n) (D : Domain n) : Mean D b := by
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    by_cases h : b = 1
    · subst b
      exact base hn D
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn.le
    apply rank_mean_step (by omega) (by omega) D (base (by omega) D) (base (by omega))
    intro V
    exact ih (b+s-1) (by omega) (by omega) (by omega) V

theorem flag_of_mean (means : ∀ {m j : ℕ}, 0 < j → j < m → ∀ U : Domain m, Mean U j)
    (D : Domain n) : FlagIntegral n D.set := by
  intro r b hr hrb hbn H₁ H₂ hH₁ hH₂
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (hrb.trans hbn).le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hrb.le
  have hs : 0 < s := by omega
  have hk : 0 < k := by omega
  have hks : k < s := by omega
  obtain ⟨U⟩ := exists_domain hr
  obtain ⟨V⟩ := exists_domain hs
  obtain ⟨c,_,_,h,_⟩ := both_orders hr hs
  rw [Nat.add_sub_cancel_left]
  exact h.flag_mean hk hks D.measurable D.fundamental U.measurable U.fundamental
    V.measurable V.fundamental (means hr (hrb.trans hbn) D).unit (means hk hks V) hH₁ hH₂

end LottTheorems.Simplex.Kim
end
