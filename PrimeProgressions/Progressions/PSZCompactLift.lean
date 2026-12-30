import Progressions.PSZIntermediate
import Progressions.PSZSplit

/-! Restrict the compact factor to a smaller group of compact directions.
The points and conditional laws live on the original space. For a
subset measurable in the compact factor, trimming preserves all the
symmetric-difference estimates used in the fibre colourings. -/

open MeasureTheory ProbabilityTheory
open scoped symmDiff
noncomputable section
namespace Progressions.PSZ.System

variable {Ω R : Type} {b : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [CommRing R] [Countable R]
  [StandardBorelSpace Ω] (S : System R μ)

theorem compact_lift (hb : S.Stable b) (c c' w : R →+ R)
    (he : ∀ x, ∃ y, c y = c' x) :
    @Relative.Fibres.Compact R _ Ω Ω (S.compactFactor hb c) b _ _ _ _
      (S.fibres hb (S.compactFactor_stable hb c) c' w) := by
  choose e heq using he
  have hu := S.compactFactor_stable hb c
  intro A hA a _ ha ε hε
  rw [real_trim hu.1 hA] at ha
  have happrox := (@Relative.Fibres.measurable_factor R _ Ω Ω m b _ _ _ _ A
    (S.fullFibres hb c) _).mp hA
  obtain ⟨E,hsub,hE,hpos,K,hK⟩ := @Relative.Fibres.Cuts.large_subset R _ Ω Ω m b
    _ _ _ _ A (S.fullFibres hb c) ε id _ _ _ (S.fullCuts hb c) happrox a ha hε
  refine ⟨E,hsub,hE,?_,K,?_⟩
  · rw [real_trim hu.1 hE]
    exact hpos
  filter_upwards [hK] with y hy
  obtain ⟨χ,hχ⟩ := hy
  refine ⟨χ ∘ e,?_⟩
  intro r s hrs
  have h := hχ (e r) (e s) hrs
  change (condExpKernel μ b y).real
    ((S.move (c (e r) + 0) ⁻¹' E) ∆ (S.move (c (e s) + 0) ⁻¹' E)) < ε at h
  change ((condExpKernel μ b y).trim hu.1).real
    ((S.move (c' r + w 0) ⁻¹' E) ∆ (S.move (c' s + w 0) ⁻¹' E)) < ε
  rw [real_trim hu.1 ((hu.2 _ hE).symmDiff (hu.2 _ hE)),map_zero,← heq r,← heq s]
  exact h

end Progressions.PSZ.System
