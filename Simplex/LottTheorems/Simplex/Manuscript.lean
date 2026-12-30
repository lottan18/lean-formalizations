import LottTheorems.Simplex.Main

/-! The implication in the manuscript, with its two citations isolated.
The separate Main file supplies an unconditional endpoint. This file keeps
the invocation of Kim's mean value formula visible in the chain of lemmas. -/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeCount

/-- Appendix B uses precisely the two-step case of Kim. Section 5 uses
the representation estimate for this one fixed Gram shape. -/
theorem manuscript_with_citations {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hK : 3 ≤ k+1) (hd : 4*(k+1)+4 ≤ d)
    (kim : KimMeanModel (k+1+1)) (kitaoka : KitaokaLowerBound Δ) :
    PowerSaving Δ :=
  powerSaving_of_kitaoka_and_arcs Δ hK hd kitaoka
    ⟨2,fun _ _ hB => mixedArcBounds_of_matrix Δ (balancedMatrixBound_of_kim kim) (by omega) hd hB⟩

/-- Same proof, discharging the pointwise representation estimate internally
using the matrix moment from the Kim branch throughout. -/
theorem manuscript_of_kim {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hK : 3 ≤ k+1) (hd : 4*(k+1)+4 ≤ d) (hne : Nondegenerate Δ)
    (kim : KimMeanModel (k+1+1)) : PowerSaving Δ :=
  manuscript_with_citations hK hd kim (kitaokaLowerBound_of_interior (by omega)
    (interiorCounts_of_near (by omega) hd (balancedMatrixBound_of_kim kim)
      (nearCounts_general hK hd (hasRealChart hK hd hne))))

end LottTheorems.Simplex
