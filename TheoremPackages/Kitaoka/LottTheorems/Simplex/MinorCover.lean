import LottTheorems.Simplex.CutNumerator
import LottTheorems.Simplex.AnalyticMomentScale

/-! Averaging the K-vertex cut inequalities with exactly the powers used in §7. -/
namespace LottTheorems.Simplex
noncomputable section
open Finset
open scoped Classical

/-- Each d-dimensional cut is bounded by its scalar norm to the dth power.
The least scalar norm is bounded by the geometric mean, including zero norms. -/
theorem minor_geometric_average {K d : ℕ} (hK : 2 ≤ K) (m : BalancedCut K → ℝ)
    (hm : ∀ C, 0 ≤ m C) {X B : ℝ} (hB : 0 ≤ B)
    (h : ∀ C, X ≤ B * (m C)^d) :
    X ≤ B * ∏ C, m C ^ (2 * balancedCutTau K d * balancedCutWeight K) := by
  have hcard : 0 < (balancedCuts K).card := Finset.card_pos.mpr
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Equiv.refl (Fin K)))⟩
  have hpos : 0 < ((balancedCuts K).card : ℝ) := Nat.cast_pos.mpr hcard
  have hne : (univ : Finset (BalancedCut K)).Nonempty := by
    apply Finset.card_pos.mp
    simpa only [Finset.card_univ, Fintype.card_coe] using hcard
  obtain ⟨C, _, hC⟩ := exists_min_image _ m hne
  refine (h C).trans (mul_le_mul_of_nonneg_left ?_ hB)
  have he : 2 * balancedCutTau K d * balancedCutWeight K =
      (d:ℝ) / (balancedCuts K).card := by
    rw [mul_assoc, balancedCutTau_mul_weight d hK]
    field_simp
  rw [he]
  calc
    _ = ∏ _D : BalancedCut K, m C ^ ((d:ℝ) / (balancedCuts K).card) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        ← Real.rpow_mul_natCast (hm C), div_mul_cancel₀ _ hpos.ne', Real.rpow_natCast]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg (hm C) _)
      (fun D hD => Real.rpow_le_rpow (hm C) (hC D hD) (by positivity))

end
end LottTheorems.Simplex
