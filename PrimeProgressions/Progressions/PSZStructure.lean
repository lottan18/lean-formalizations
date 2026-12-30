import Progressions.PSZCompactJoint
import Progressions.PSZCompactLift
import Progressions.PSZSmith

open Module MeasureTheory Set Filter
open scoped Classical symmDiff
noncomputable section
namespace Progressions.PSZ
namespace System
variable {Ω R : Type} {b : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [CommRing R] [Countable R] [StandardBorelSpace Ω]
  (S : System R μ)

/-! Choose a maximal subgroup of compact directions. This is a
Noetherian argument on subgroups of a finitely generated lattice. -/

omit [Countable R] in
lemma compactFactor_zero (hb : S.Stable b) : S.compactFactor hb 0 = m := by
  let D := S.fullFibres hb 0
  refine le_antisymm (@Relative.Fibres.factor_le R _ Ω Ω m b _ _ _ _ D) ?_
  intro A hA
  apply (@Relative.Fibres.measurable_factor R _ Ω Ω m b _ _ _ _ A D _).mpr
  apply @Relative.Fibres.approx_of_small R _ Ω Ω m b _ _ _ _ A D hA
  intro ε he
  refine ⟨1,Eventually.of_forall fun y => ⟨fun _ => 0,fun x z _ => ?_⟩⟩
  change (ProbabilityTheory.condExpKernel μ b y).real ((S.move (0+0) ⁻¹' A) ∆ (S.move (0+0) ⁻¹' A)) < ε
  simpa using he

def Large (hb : S.Stable b) (H : Submodule ℤ R) : Prop :=
  ∃ c : R →+ R, (∀ x, x ∈ H ↔ ∃ r, c r = x) ∧ b < S.compactFactor hb c

variable [Module.Finite ℤ R]

omit [Countable R] in
theorem maximal_large (hb : S.Stable b) (hle : b < m) :
    ∃ (H : Submodule ℤ R) (c : R →+ R),
      (∀ x, x ∈ H ↔ ∃ r, c r = x) ∧ b < S.compactFactor hb c ∧
      ∀ r ∉ H, ¬ S.Large hb (H ⊔ Submodule.span ℤ {r}) := by
  have h0 : S.Large hb ⊥ := by
    refine ⟨0,fun x => ?_,?_⟩
    · simp [eq_comm]
    · rwa [S.compactFactor_zero hb]
  have wf := IsNoetherian.wf (inferInstance : IsNoetherian ℤ R)
  obtain ⟨H,⟨c,hc,hbig⟩,hH⟩ := wf.has_min {H | S.Large hb H} ⟨⊥,h0⟩
  refine ⟨H,c,hc,hbig,fun r hr h => hH _ h (lt_iff_le_not_ge.mpr ⟨le_sup_left,?_⟩)⟩
  intro hle'
  exact hr ((Submodule.span_singleton_le_iff_mem r H).mp (le_trans le_sup_right hle'))


variable [Module.Free ℤ R]

/-- A proper recurrent factor extends to a strictly larger recurrent
factor. The choice of subgroup is maximal among subgroups with a
nontrivial relatively compact factor. -/
theorem extend (hb : S.SZP b) (hle : b < m) :
    ∃ u, b < u ∧ S.SZP (m:=m) u := by
  obtain ⟨H,c,hc,hlarge,hmax⟩ := S.maximal_large hb.1 hle
  have mix (r : R) (hr : r ∉ H) :
      S.MixingAlong b (S.compactFactor hb.1 c) r := by
    by_contra hn
    obtain ⟨c',hc'⟩ := Split.parametrize (H ⊔ Submodule.span ℤ {r})
    apply hmax r hr
    refine ⟨c',hc',S.larger_compact hb.1 H c c' hn (fun g => (hc g).mp)
      (fun x => (hc' _).mpr ⟨x,rfl⟩) ?_⟩
    exact (Submodule.fg_iff_addSubgroup_fg H).mp (IsNoetherian.noetherian _)
  obtain ⟨J,hJ,L,hC,hW⟩ := Split.exists_split H
  refine ⟨_,hlarge,S.primitive hb (S.compactFactor_stable hb.1 c) hlarge.le L ?_
    (fun g hg => mix _ (hW g hg))⟩
  exact S.compact_lift hb.1 c L.c L.w (fun x => (hc _).mp (hC x))

/-- Polynomial multiple recurrence for a finitely generated free
additive group, in the positive lower mean formulation. -/
theorem recurrence : S.SZP m := by
  obtain ⟨b,hb⟩ := S.maximal_szp
  have he : b = m := by
    by_contra hn
    obtain ⟨u,hlt,hu⟩ := S.extend (m:=m) hb.1 (lt_of_le_of_ne hb.1.1.1 hn)
    exact hlt.not_ge (hb.2 hu hlt.le)
  exact he ▸ hb.1

end System
end Progressions.PSZ

