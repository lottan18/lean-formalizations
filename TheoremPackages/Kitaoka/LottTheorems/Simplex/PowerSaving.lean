import LottTheorems.Simplex.MajorGlobal
import LottTheorems.Simplex.GramEuler
import LottTheorems.Simplex.LocalProduct
import LottTheorems.Simplex.FlagDomain

/-! The power saving for the original lattice simplex. In this route the only
external inputs are a two-step lattice mean and a theta-series error estimate.
The local product, its lower bound, both arc estimates, and induction are proved. -/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeCount Filter MeasureTheory Set

theorem powerSaving_of_kim_and_theta {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hK : 3 ≤ k+1) (hd : 4*(k+1)+4 ≤ d) (hΔ : Nondegenerate Δ)
    (model : KimMeanModel (k+1+1))
    (hθ : ∀ Γ : Fin (k+1) → Point d, ∀ hΓ : StandardShape Γ,
      GramThetaError (gramLocalDensities hΓ.1 (by omega))) : PowerSaving Δ := by
  obtain ⟨Γ,hΓ,hs⟩ := standardShape_exists hΔ (by omega)
  apply (powerSaving_iff_of_copies hs).mp
  exact powerSaving_of_kitaoka_and_arcs Γ hK hd
    (kitaoka_of_theta (by omega) (by omega) hΓ _ (hθ Γ hΓ))
    ⟨2,fun _ _ hB => mixedArcBounds_of_matrix Γ (balancedMatrixBound_of_kim model) (by omega) hd hB⟩

theorem powerSaving_of_full_count {K d B : ℕ} (Δ : Fin K → Point d) (hK : 3 ≤ K)
    (hd : 4*K+4 ≤ d) (model : BalancedMatrixBound K) (hB : 1 < B)
    (hbox : ∃ b > (0:ℝ), ∀ᶠ N : ℕ in atTop, 0 < N/B ∧
      b*(N:ℝ)^(countExponent K d) ≤ weightedCount Δ N (N/B) (fun _ _ => 1)) : PowerSaving Δ := by
  obtain ⟨b,hb,he⟩ := hbox
  obtain ⟨Nb,hm⟩ := eventually_atTop.mp he
  obtain ⟨C,κ,γ,hC,hκ,hγ,h⟩ := mixedArcBounds_of_matrix Δ model (by omega) hd hB
  exact powerSaving_of_eventually_small_arcs (Nb := Nb) Δ hK hb hC hκ hγ
    (fun N => N/B) (fun N hN => hm N hN.le) h

end LottTheorems.Simplex
