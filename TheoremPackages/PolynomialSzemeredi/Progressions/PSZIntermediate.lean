import Progressions.PSZDisintegration
import Progressions.PSZCompactFactor

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped ENNReal NNReal Topology
noncomputable section
namespace Progressions.PSZ
variable {Ω R W : Type} {b u : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [CommRing R] [CommRing W]

namespace System
variable (S : System R μ) [StandardBorelSpace Ω]

def fullFibres (hb : S.Stable b) (c : R →+ R) :
    @Relative.Fibres R _ Ω Ω m b μ (μ.trim hb.1)
      (S.pair c (AddMonoidHom.id R))
      ((S.restrict hb).pair (m:=b) c (AddMonoidHom.id R)) := by
  refine @Relative.Fibres.mk R _ Ω Ω m b _ _ _ _
    (fun y => condExpKernel μ b y) (fun _ => inferInstance) ?_ ?_ ?_
  · intro A hA
    exact (measurable_condExpKernel (μ:=μ) (m:=b) hA).ennreal_toReal
  · intro A hA
    have he := condExpKernel_ae_eq_trim_condExp (μ:=μ) hb.1 hA
    rw [integral_congr_ae he,← integral_trim hb.1 stronglyMeasurable_condExp,
      integral_condExp hb.1]
    exact (integral_indicator_one (μ:=μ) hA).symm
  · intro r s A hA
    exact S.kernel_equiv hb (c r + s) hA

theorem fullCuts (hb : S.Stable b) (c : R →+ R) :
    @Relative.Fibres.Cuts R _ Ω Ω m b _ _ _ _ (S.fullFibres hb c) id := by
  refine @Relative.Fibres.Cuts.mk R _ Ω Ω m b _ _ _ _ _ _ (fun A hA => hb.1 A hA) ?_
  intro A hA
  have hi : Integrable (A.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator (hb.1 _ hA)
  have he := condExpKernel_ae_eq_trim_condExp (μ:=μ) hb.1 (hb.1 A hA)
  rw [condExp_of_stronglyMeasurable hb.1
    (measurable_const.indicator hA).stronglyMeasurable hi] at he
  exact he

abbrev compactFactor (hb : S.Stable b) (c : R →+ R) :=
  @Relative.Fibres.factor R _ Ω Ω m b _ _ _ _ (S.fullFibres hb c)

variable [Countable R]

theorem compactFactor_stable (hb : S.Stable b) (c : R →+ R) :
    S.Stable (S.compactFactor hb c) := by
  refine ⟨@Relative.Fibres.factor_le R _ Ω Ω m b _ _ _ _ (S.fullFibres hb c),fun g => ?_⟩
  have ht := @Relative.Fibres.stable R _ Ω Ω m b _ _ _ _ (S.fullFibres hb c) _ _ 0 g
  change Measurable[S.compactFactor hb c,S.compactFactor hb c] (S.move (c 0+g)) at ht
  rwa [map_zero,zero_add] at ht

theorem le_compactFactor (hb : S.Stable b) (c : R →+ R) :
    b ≤ S.compactFactor hb c :=
  fun _ hA => @Relative.Fibres.Cuts.base_le R _ Ω Ω m b _ _ _ _
    (S.fullFibres hb c) id _ (S.fullCuts hb c) _ hA

