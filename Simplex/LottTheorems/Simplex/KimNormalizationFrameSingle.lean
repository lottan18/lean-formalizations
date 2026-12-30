import LottTheorems.Simplex.KimNormalizationFrameIntegral

/-! # Equal ranks in the first unfolding

If the lower and upper members have the same rank, primitiveness
forces equality. The quotient lattice then has rank zero and
determinant one. -/

noncomputable section
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {n r s : ℕ}

theorem equal_rank_primitive (F : KimFlags n r r) : F.val.lower = F.val.upper := by
  have h : realSpan F.val.lower = realSpan F.val.upper := by
    apply Submodule.eq_of_le_of_finrank_eq (realSpan_mono F.val.inclusion)
    rw [realSpan_rank_eq,realSpan_rank_eq,F.property.1,F.property.2]
  exact F.val.lower_primitive.trans ((congrArg integerPoints h).trans F.val.upper_primitive.symm)

def equalRankEquiv (n r : ℕ) : QuotientLattices n r ≃ KimFlags n r r where
  toFun L := ⟨⟨L.val,L.val,le_rfl,L.property.1,L.property.1⟩,L.property.2,L.property.2⟩
  invFun F := ⟨F.val.lower,F.val.lower_primitive,F.property.1⟩
  left_inv _ := rfl
  right_inv F := kimFlags_ext rfl (equal_rank_primitive F)

theorem flagCount_equal_rank (x : RealSL n) (r : ℕ) (H : ℝ) :
    transportedFlagCount (inverseFrame x).toContinuousLinearMap r r H H = quotientCount r H x := by
  classical
  rw [kim_count_eq_tsum,← (equalRankEquiv n r).tsum_eq,quotientCount]
  apply tsum_congr
  intro L
  have h : x ∈ kimWindow (equalRankEquiv n r L) H H ↔ kimHeight L.val x ≤ H := and_self_iff
  simp only [Set.indicator,h]

theorem rank_zero_eq_bot (B : QuotientLattices s 0) : B.val = ⊥ := by
  have : Subsingleton B.val := (finrank_eq_zero_iff_of_free ℤ B.val).mp B.property.2
  apply eq_bot_iff.mpr
  intro x hx
  exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : B.val) 0)

theorem quotientCount_zero (x : RealSL s) {H : ℝ} (hH : 1 ≤ H) :
    quotientCount 0 H x = 1 := by
  obtain ⟨B⟩ := quotient_nonempty (Nat.zero_le s)
  rw [quotientCount,tsum_eq_single B]
  · rw [rank_zero_eq_bot,kimHeight,det_bot,if_pos hH]
  · intro B' h
    exact (h (Subtype.ext ((rank_zero_eq_bot B').trans (rank_zero_eq_bot B).symm))).elim

theorem quotientIntegral_zero (D : Set (RealSL s)) {H : ℝ} (hH : 1 ≤ H) :
    quotientIntegral D 0 H = haarMeasure s D := by
  unfold quotientIntegral
  simp_rw [fun x : RealSL s => quotientCount_zero x hH]
  exact setLIntegral_one _

theorem quotientIntegral_zero_radius (D : Set (RealSL s)) {H α : ℝ}
    (hα : α ∈ Ioc (0:ℝ) H) :
    quotientIntegral D 0 (quotientRadius 0 s H α) = haarMeasure s D := by
  apply quotientIntegral_zero
  simpa [quotientRadius] using (one_le_div hα.1).mpr hα.2

end LottTheorems.Simplex.Kim
