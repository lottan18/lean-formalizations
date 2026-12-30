import Progressions.PSZCompactConvolution
import Progressions.PSZMixUniform
import Progressions.PSZTemplates
import Progressions.PSZIntermediate
import Progressions.PSZRelative

/-!
# Enlarging the subgroup of compact directions

A jointly invariant kernel whose convolution is not measurable on the
base supplies a nontrivial compact factor for all the directions fixing
the kernel. The factor and all conditional laws use the original ambient
space throughout.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Classical
namespace Progressions.PSZ.System
open Mix.Rel
variable {Ω R : Type} {b : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [CommRing R] [Countable R]
    (S : Progressions.PSZ.System R μ)

theorem convolution_measurable (hb : S.Stable b) (c : R →+ R)
    {F : Ω × Ω → ℝ} {φ : Ω → ℝ} {B C : ℝ}
    (hF : Measurable F) (hφ : Measurable φ) (hC : ∀ z, |F z| ≤ C) (hB : ∀ x, |φ x| ≤ B)
    (hfix : ∀ x, c x ∈ fixed (S.over hb (AddMonoidHom.id R)) F) :
    Measurable[S.compactFactor hb c] (convolution (S.over hb (AddMonoidHom.id R)) F φ) := by
  let T := S.over hb (AddMonoidHom.id R)
  have hmove (x : R) : (S.pair c (AddMonoidHom.id R)).move x 0 = T.move (c x) := by
    change S.move (c x + 0) = S.move (c x)
    rw [add_zero]
  have hf := convolution_compact T c hfix hF hφ hC hB (S.fullFibres hb c) hmove (fun _ => rfl)
  exact @Relative.Fibres.Cuts.measurable R _ Ω Ω m b _ _ _ _ (S.fullFibres hb c) id
    _ _ _ _ (S.fullCuts hb c) hf

theorem compact_of_kernel (hb : S.Stable b) (c : R →+ R)
    {F : Ω × Ω → ℝ} {φ : Ω → ℝ} {B C : ℝ}
    (hF : Measurable F) (hφ : Measurable φ) (hC : ∀ z, |F z| ≤ C) (hB : ∀ x, |φ x| ≤ B)
    (hfix : ∀ x, c x ∈ fixed (S.over hb (AddMonoidHom.id R)) F)
    (hn : ∀ g, Measurable[b] g →
      ¬ convolution (S.over hb (AddMonoidHom.id R)) F φ =ᵐ[μ] g) :
    b < S.compactFactor hb c := by
  refine lt_iff_le_not_ge.mpr ⟨S.le_compactFactor hb c,fun h => ?_⟩
  exact hn _ ((S.convolution_measurable hb c hF hφ hC hB hfix).mono h le_rfl) .rfl

omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [Countable R] in
private theorem joint_fixed {F : Ω × Ω → ℝ} {H : Submodule ℤ R} {r : R} (hb : S.Stable b)
    (hH : H.toAddSubgroup ≤ fixed (S.over hb (AddMonoidHom.id R)) F)
    (hr : r ∈ fixed (S.over hb (AddMonoidHom.id R)) F)
    {z : R} (hz : z ∈ H ⊔ Submodule.span ℤ ({r} : Set R)) :
    z ∈ fixed (S.over hb (AddMonoidHom.id R)) F := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨n,rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact AddSubgroup.add_mem _ (hH hx) (AddSubgroup.zsmul_mem _ hr n)


/-- If relative mixing fails on an intermediate compact factor,
the joint projection gives a nontrivial compact factor for the
enlarged group. No ergodicity assumption is needed. -/
theorem larger_compact (hb : S.Stable b) (H : Submodule ℤ R) (c c' : R →+ R)
    {r : R} (hr : ¬ S.MixingAlong b (S.compactFactor hb c) r)
    (hc : ∀ g ∈ H, ∃ x, c x = g)
    (hc' : ∀ x, c' x ∈ H ⊔ Submodule.span ℤ ({r} : Set R))
    (hH : H.toAddSubgroup.FG) :
    b < S.compactFactor hb c' := by
  let T := S.over hb (AddMonoidHom.id R)
  have hu := S.compactFactor_stable hb c
  have hw : Fails (S.compactFactor hb c) T r := hr
  have htemp (φ : Ω → ℝ) (hφ : Measurable[S.compactFactor hb c] φ)
      (B : ℝ) (hB : 1 ≤ B) (hf : ∀ x, |φ x| ≤ B) : Templates T H.toAddSubgroup φ := by
    intro ε he
    obtain ⟨K,ψ,hψ,hb',h⟩ := @Relative.Fibres.Cuts.templates R _ Ω Ω m b _ _ _ _
      (S.fullFibres hb c) id _ _ _ (S.fullCuts hb c) φ hφ B ε hf (zero_le_one.trans hB) he
    refine ⟨K,ψ,fun i => good_bounded (hψ i) (hb' i),fun g hg => ?_⟩
    obtain ⟨x,rfl⟩ := hc g hg
    obtain ⟨χ,hχ,hclose⟩ := h x
    refine ⟨χ,hχ,?_⟩
    change (∫ t, |φ (S.move (c x + 0) t) - ψ (χ t) t| ∂μ) ≤ ε at hclose
    rw [add_zero] at hclose
    exact hclose
  obtain ⟨φ,B,F,_,hφ,hbound,_,hF,hC,hHF,hrF,hnot⟩ :=
    joint_witness T hH hu.1 (fun g _ => hu.2 g) (hu.2 r) hw htemp
  exact S.compact_of_kernel hb c' (hF.mono (prod_le hu.1) le_rfl) (hφ.mono hu.1 le_rfl)
    hC hbound (fun x => S.joint_fixed hb hHF hrF (hc' x)) hnot

end Progressions.PSZ.System

