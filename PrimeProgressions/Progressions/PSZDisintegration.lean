import Progressions.PSZMaximal
import Progressions.PSZCompactKernel
import Progressions.PSZMixRelEvents
import Mathlib.Probability.Kernel.Condexp

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped ENNReal NNReal
noncomputable section
namespace Progressions.PSZ
variable {Ω R : Type} {b u : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [CommRing R]

/-! Realize intermediate factors by trimming the original measure. All
conditional laws are taken on the ambient standard Borel space first.
The intermediate measurable spaces need no standard Borel assumption. -/
namespace System
variable (S : System R μ) {W : Type} [CommRing W]

omit [IsProbabilityMeasure μ] in
lemma trim_inv (hu : S.Stable u) (g : R) :
    @MeasurePreserving Ω Ω u u (S.move g) (μ.trim hu.1) (μ.trim hu.1) := by
  refine @MeasurePreserving.mk Ω Ω u u _ _ _ (hu.2 g) (@Measure.ext Ω u _ _ fun A hA => ?_)
  rw [Measure.map_apply (mα:=u) (mβ:=u) (hu.2 g) hA,trim_measurableSet_eq hu.1 (hu.2 g hA),
    trim_measurableSet_eq hu.1 hA]
  exact (S.inv g).measure_preimage (hu.1 A hA).nullMeasurableSet

def restrict (hu : S.Stable u) : @System Ω u R _ (μ.trim hu.1) :=
  @System.mk Ω u R _ _ S.move S.zero S.add (S.trim_inv hu)

def over (hb : S.Stable b) (f : W →+ R) : Mix.Rel.System W μ where
  move w := S.move (f w)
  zero x := by simp only [map_zero,S.zero]
  add r s x := by simp only [map_add,S.add]
  inv w := S.inv (f w)
  base := b
  le := hb.1
  stable w := hb.2 (f w)

def pair (c w : R →+ R) : Relative.Action R μ where
  move r s := S.move (c r + w s)
  zero x := by simp [S.zero]
  add a b x y z := by
    rw [map_add,map_add,show c a + c x + (w b + w y) = c a + w b + (c x + w y) by abel,S.add]
  inv _ _ := S.inv _

omit [IsProbabilityMeasure μ] in
lemma real_trim (hu : u ≤ m) {A : Set Ω} (hA : MeasurableSet[u] A) :
    (μ.trim hu).real A = μ.real A := by
  simp only [measureReal_def,trim_measurableSet_eq hu hA]

instance prob_trim (hu : u ≤ m) : @IsProbabilityMeasure Ω u (μ.trim hu) := by
  refine @IsProbabilityMeasure.mk Ω u _ ?_
  rw [trim_measurableSet_eq hu (@MeasurableSet.univ Ω u),measure_univ]

variable [StandardBorelSpace Ω]

lemma kernel_equiv (hb : S.Stable b) (g : R) {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ y ∂μ.trim hb.1, (condExpKernel μ b y).real (S.move g ⁻¹' A) =
      (condExpKernel μ b (S.move g y)).real A := by
  let T := S.over hb (AddMonoidHom.id R)
  have hf := Mix.Rel.good_ind (μ:=μ) A hA
  have h : (fun x => (μ⟦A | b⟧) (S.move g x)) =ᵐ[μ] μ⟦S.move g ⁻¹' A | b⟧ := by
    have ha := Mix.Rel.proj_act T hf g
    have he : T.act g (Mix.Rel.ind A) =
        (S.move g ⁻¹' A).indicator fun _ => (1:ℝ) := by
      ext x
      exact (Set.indicator_comp_right (S.move g) (g:=fun _ => (1:ℝ)) (s:=A)).symm
    rw [he] at ha
    exact ha
  have he : (fun y => (condExpKernel μ b y).real (S.move g ⁻¹' A)) =ᵐ[μ]
      (fun y => (condExpKernel μ b (S.move g y)).real A) := (condExpKernel_ae_eq_condExp (μ:=μ) hb.1 ((S.inv g).measurable hA)).trans
    (h.symm.trans ((S.inv g).quasiMeasurePreserving.ae
      (condExpKernel_ae_eq_condExp (μ:=μ) hb.1 hA).symm))
  have h₁ := (measurable_condExpKernel (μ:=μ) (m:=b) ((S.inv g).measurable hA)).ennreal_toReal
  have h₂ := ((measurable_condExpKernel (μ:=μ) (m:=b) hA).ennreal_toReal.comp (hb.2 g))
  exact (h₁.stronglyMeasurable.ae_eq_trim_iff hb.1 h₂.stronglyMeasurable).mpr he


def fibres (hb : S.Stable b) (hu : S.Stable u) (c w : R →+ R) :
    @Relative.Fibres R _ Ω Ω u b (μ.trim hu.1) (μ.trim hb.1)
      ((S.restrict hu).pair (m:=u) c w) ((S.restrict hb).pair (m:=b) c w) := by
  refine @Relative.Fibres.mk R _ Ω Ω u b _ _ _ _
    (fun y => (condExpKernel μ b y).trim hu.1) ?_ ?_ ?_ ?_
  · intro y
    infer_instance
  · intro A hA
    simp_rw [measureReal_def,trim_measurableSet_eq hu.1 hA]
    exact (measurable_condExpKernel (μ:=μ) (m:=b) (hu.1 A hA)).ennreal_toReal
  · intro A hA
    simp_rw [measureReal_def,trim_measurableSet_eq hu.1 hA]
    have hm := (measurable_condExpKernel (μ:=μ) (m:=b) (hu.1 A hA)).ennreal_toReal
    rw [← integral_trim hb.1 hm.stronglyMeasurable]
    change μ.real A = ∫ y, (condExpKernel μ b y).real A ∂μ
    rw [integral_congr_ae (condExpKernel_ae_eq_condExp (μ:=μ) hb.1 (hu.1 A hA)),
      integral_condExp hb.1]
    exact (integral_indicator_one (μ:=μ) (hu.1 A hA)).symm
  · intro r s A hA
    let g := c r + w s
    change ∀ᵐ y ∂μ.trim hb.1, ((condExpKernel μ b y).trim hu.1).real (S.move g ⁻¹' A) =
      ((condExpKernel μ b (S.move g y)).trim hu.1).real A
    simp_rw [measureReal_def,trim_measurableSet_eq hu.1 (hu.2 g hA),
      trim_measurableSet_eq hu.1 hA]
    exact S.kernel_equiv hb g (hu.1 A hA)

end System
end Progressions.PSZ

