import LottTheorems.Simplex.KimLift

/-! Standard primitive pairs for Kim's two-step integral. -/
open Module SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
open SimplexDensity.LatticeCount
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

theorem plane_ker (r s : ℕ) : plane r s = LinearMap.ker (realTail r s) := by
  ext x
  constructor
  · intro hx
    apply LinearMap.mem_ker.mpr
    ext j
    exact hx j
  · intro h j
    have e := LinearMap.mem_ker.mp h
    exact congrArg (fun y : Ambient s => y j) e

theorem plane_rank (r s : ℕ) : finrank ℝ (plane r s) = r := by
  have hs : Function.Surjective (realTail r s) := by
    intro y
    obtain ⟨v,hv⟩ := (splitVec r s ℝ).surjective (0,WithLp.ofLp y)
    refine ⟨WithLp.toLp 2 v,?_⟩
    change WithLp.toLp 2 ((splitVec r s ℝ v).2) = y
    rw [hv]
  have eq := (realTail r s).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,← plane_ker] at eq
  have he (n : ℕ) : finrank ℝ (Ambient n) = n := finrank_euclideanSpace_fin
  rw [he,he] at eq
  omega

abbrev baseLattice (r s : ℕ) := liftLattice r (⊥ : Submodule ℤ (Fin s → ℤ))

theorem base_eq (r s : ℕ) : baseLattice r s = integerPoints (plane r s) := by
  ext x
  rw [mem_integerPoints,plane_ker,LinearMap.mem_ker,tail_embedding]
  change intTail r s x = 0 ↔ _
  exact (map_eq_zero_iff _ (integerEmbedding_injective s)).symm

theorem base_rank (r s : ℕ) : finrank ℤ (baseLattice r s) = r := by
  rw [baseLattice,rank_lift,finrank_bot,add_zero]

theorem base_span (r s : ℕ) : realSpan (baseLattice r s) = plane r s := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rw [base_eq]
    exact realSpan_integerPoints_le _
  · rw [realSpan_rank_eq,base_rank,plane_rank]

def standardPair (r : ℕ) {d : ℕ} (B : Submodule ℤ (Fin s → ℤ))
    (hb : IsPrimitive B) (hd : finrank ℤ B = d) : KimFlags (r+s) r (r+d) :=
  ⟨⟨baseLattice r s,liftLattice r B,Submodule.comap_mono bot_le,
     by rw [base_eq]; exact integerPoints_primitive _,lift_primitive B hb⟩,
   base_rank r s,(rank_lift B).trans (congrArg (r + ·) hd)⟩

end LottTheorems.Simplex.Kim
end
