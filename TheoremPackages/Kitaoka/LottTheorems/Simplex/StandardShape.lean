import LottTheorems.Simplex.GramUniversality
import LottTheorems.Simplex.KitaokaLocal
import LottTheorems.Simplex.Assembly
import LottTheorems.Simplex.Corollaries

/-! Reduce the theorem to a representative of the similarity class.
A further dilation by four arranges the starting congruences at 2.
Existence alone does not give a uniform bound on local densities. -/

namespace LottTheorems.Simplex
open Filter Topology
noncomputable section

theorem Nondegenerate.dilation {K d : ℕ} {Δ : Fin K → Point d}
    (h : Nondegenerate Δ) {D : ℤ} (hD : 0 < D) :
    Nondegenerate (fun i => dilateTranslate 0 D (Δ i)) := by
  let f := LinearEquiv.smulOfNeZero ℝ (Fin d → ℝ) (D : ℝ) (by exact_mod_cast hD.ne')
  have hmap := AffineIndependent.map' h f.toLinearMap.toAffineMap f.injective
  have he : f.toLinearMap.toAffineMap ∘ (fun i j => (Δ i j : ℝ)) =
      fun i j => (dilateTranslate 0 D (Δ i) j : ℝ) := by
    funext i j
    change (D : ℝ) * (Δ i j : ℝ) = _
    simp [dilateTranslate]
  rw [he] at hmap
  exact hmap

def StandardShape {k d : ℕ} (Δ : Fin (k+1) → Point d) : Prop :=
  Nondegenerate Δ ∧ (∀ i j, (16:ℤ) ∣ referenceGram Δ i j) ∧
    (∀ n : ℕ, ∃ Y : Fin k → Point d, GramRepresentation (anchoredRows Δ) Y n) ∧
    (∀ m n : ℕ, 0 < m → 0 < residueGramCount Δ m n)

theorem standardShape_exists {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hΔ : Nondegenerate Δ) (hd : 4*k ≤ d) :
    ∃ Γ : Fin (k+1) → Point d, StandardShape Γ ∧
      (∀ A, HasSimilarCopy Γ A ↔ HasSimilarCopy Δ A) := by
  let V := fun i => dilateTranslate 0 4 (Δ i)
  obtain ⟨D,hD,hs,hrep⟩ := integrally_represented_similar_shape V hd
  let Γ := fun i => dilateTranslate 0 D (V i)
  refine ⟨Γ,⟨(hΔ.dilation (by decide : (0:ℤ) < 4)).dilation hD, ?_, hrep, ?_⟩,
    fun A => (hs A).trans (similarCopies_scaled_shape Δ A (by decide : (0:ℤ) < 4))⟩
  · intro i j
    unfold referenceGram latticeDot
    apply Finset.dvd_sum
    intro t _
    refine ⟨D^2 * (anchoredRows Δ i t * anchoredRows Δ j t), ?_⟩
    simp [anchoredRows, Γ, V, dilateTranslate]
    <;> ring
  · intro m n hm
    letI : NeZero m := ⟨hm.ne'⟩
    obtain ⟨Y,hY⟩ := hrep n
    exact Nat.card_pos_iff.mpr ⟨⟨⟨_,residueGramEquations_of_representation
      (Δ := Γ) hY m⟩⟩, inferInstance⟩

theorem powerSaving_iff_of_copies {K d : ℕ} {Δ Γ : Fin K → Point d}
    (hs : ∀ A, HasSimilarCopy Γ A ↔ HasSimilarCopy Δ A) :
    PowerSaving Γ ↔ PowerSaving Δ := by
  simp only [PowerSaving, hs]

/-- The theta-series estimate for the local densities and real coefficient. -/
def GramThetaError {k d : ℕ} {Δ : Fin (k+1) → Point d} (ρ : GramLocalDensities Δ) : Prop :=
  ∃ E ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop,
    let detFactor := (((n:ℝ) • (referenceGram Δ).map (Int.cast : ℤ → ℝ)).det)^(((d-(k+1):ℕ):ℝ)/2)
    |(gramRepresentationCount (anchoredRows Δ) n : ℝ) - realGramFactor k d*ρ.product n*detFactor| ≤
      E*(gramMinimum Δ n : ℝ)^(((k:ℝ)+1-(d:ℝ)/2)/2)*detFactor

theorem powerSaving_of_standard_estimates {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hK : 3 ≤ k+1) (hd : 4*(k+1)+4 ≤ d) (hΔ : Nondegenerate Δ)
    (htheta : ∀ Γ : Fin (k+1) → Point d, StandardShape Γ →
      ∃ ρ : GramLocalDensities Γ, (∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop, c ≤ ρ.product n) ∧
        GramThetaError ρ)
    (harcs : ∀ Γ : Fin (k+1) → Point d, StandardShape Γ →
      ∃ Bmin : ℕ, ∀ B ≥ Bmin, 1 < B → MixedArcBounds Γ B) :
    PowerSaving Δ := by
  obtain ⟨Γ,hΓ,hs⟩ := standardShape_exists hΔ (by omega)
  obtain ⟨ρ,hB,hC⟩ := htheta Γ hΓ
  apply (powerSaving_iff_of_copies hs).mp
  exact powerSaving_of_kitaoka_and_arcs Γ hK hd
    (kitaokaLowerBound_of_classical_estimates (by omega) (by omega) hΓ.1 ρ hB hC) (harcs Γ hΓ)

end
end LottTheorems.Simplex
