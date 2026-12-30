import Progressions.PSZDisintegration
import Progressions.PSZCompactFactor

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped ENNReal NNReal Topology
noncomputable section
namespace Progressions.PSZ
variable {Ω R W : Type} {b u : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [CommRing R] [CommRing W]

/-- Conditioning a factor-measurable function on a smaller factor is
independent of whether the ambient measure was first restricted. -/
lemma trim_cond (hu : u ≤ m) (hb : b ≤ u) {f : Ω → ℝ}
    (hf : Measurable[u] f) (hi : Integrable f (μ.trim hu)) :
    (μ.trim hu)[f | b] =ᵐ[μ] μ[f | b] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (le_trans hb hu)
    (integrable_of_integrable_trim hu hi)
    (fun _ _ _ => (integrable_of_integrable_trim hu integrable_condExp).integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro s hs _
  rw [setIntegral_trim hu (stronglyMeasurable_condExp.mono hb) (hb _ hs),
     setIntegral_trim hu hf.stronglyMeasurable (hb _ hs)]
  exact setIntegral_condExp hb hi hs

namespace System
variable (S : System R μ)

variable (b u) in
def MixingAlong (g : R) : Prop :=
  ∀ f : Ω → ℝ, Measurable[u] f → Mix.Rel.Good μ f → μ[f | b] =ᵐ[μ] 0 →
    Tendsto (fun H => av H (fun h => Mix.Rel.l1 μ
      (μ[f * (f ∘ S.move (h • g)) | b]))) atTop (𝓝 0)

def relative (hb : S.Stable b) (hu : S.Stable u) (h : b ≤ u)
    (i : W →+ R) : @Mix.Rel.System Ω u W _ (μ.trim hu.1) :=
  (S.restrict hu).over (m:=u) (b:=b) ⟨h,hb.2⟩ i

theorem relative_weak (hb : S.Stable b) (hu : S.Stable u) (h : b ≤ u)
    (i : W →+ R) (hi : ∀ g, g ≠ 0 → S.MixingAlong b u (i g)) :
    @Mix.Rel.WeakMix Ω u _ W _ (S.relative hb hu h i) := by
  intro g hg f hf hz
  have hf' : Mix.Rel.Good μ f := by
    obtain ⟨C,hC,he⟩ := hf.2
    exact ⟨hf.1.mono hu.1 le_rfl,C,hC,ae_of_ae_trim hu.1 he⟩
  have hz' : μ[f | b] =ᵐ[μ] 0 :=
    (trim_cond hu.1 h hf.1 (hf.int (m:=u))).symm.trans (ae_of_ae_trim hu.1 hz)
  refine (hi g hg f hf.1 hf' hz').congr fun H => ?_
  apply congrArg (av H)
  funext n
  let T := S.relative hb hu h i
  let a := f * (f ∘ S.move (n • i g))
  have he : a = f * T.act (m:=u) (n • g) f := by
    ext x
    simp only [a,T,relative,over,restrict,Mix.Rel.act_apply,Pi.mul_apply,
      Function.comp_apply,map_nsmul]
  have ha : @Mix.Rel.Good Ω u (μ.trim hu.1) a := by
    rw [he]
    exact hf.mul (m:=u) (hf.act (m:=u) T _)
  change Mix.Rel.l1 μ (μ[a|b]) = _
  refine (integral_congr_ae ((trim_cond hu.1 h ha.1 (ha.int (m:=u))).fun_comp abs)).symm.trans ?_
  rw [he]
  apply integral_trim hu.1
  exact (continuous_abs.comp_stronglyMeasurable (stronglyMeasurable_condExp.mono h))


variable [StandardBorelSpace Ω]

lemma cuts (hb : S.Stable b) (hu : S.Stable u) (h : b ≤ u) (c w : R →+ R) :
    @Relative.Fibres.Cuts R _ Ω Ω u b _ _ _ _ (S.fibres hb hu c w) id := by
  refine @Relative.Fibres.Cuts.mk R _ Ω Ω u b _ _ _ _ _ _ (fun A hA => h A hA) ?_
  intro A hA
  have hi : Integrable (A.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator (hb.1 _ hA)
  have he := condExpKernel_ae_eq_trim_condExp (μ:=μ) hb.1 (hb.1 A hA)
  rw [condExp_of_stronglyMeasurable hb.1
    (measurable_const.indicator hA).stronglyMeasurable hi] at he
  filter_upwards [he] with y hy
  change ((condExpKernel μ b y).trim hu.1).real A = _
  rw [measureReal_def,trim_measurableSet_eq hu.1 (h _ hA)]
  exact hy

lemma kernel_on (hb : S.Stable b) (hu : S.Stable u) (h : b ≤ u)
    {A : Set Ω} (hA : MeasurableSet[u] A) :
    (fun y => ((condExpKernel μ b y).trim hu.1).real A) =ᵐ[μ] (μ.trim hu.1)⟦A | b⟧ := by
  simp_rw [measureReal_def,trim_measurableSet_eq hu.1 hA]
  have hf : Measurable[u] (Mix.Rel.ind A) := measurable_const.indicator hA
  exact (condExpKernel_ae_eq_condExp hb.1 (hu.1 _ hA)).trans
    (trim_cond hu.1 h hf ((@Mix.Rel.good_ind Ω u _ A hA).int (m:=u))).symm

lemma error_eq (hb : S.Stable b) (hu : S.Stable u) (h : b ≤ u)
    (c w : R →+ R) {ι : Type} [Fintype ι] (B : ι → Set Ω)
    (hB : ∀ i, MeasurableSet[u] (B i)) :
    (∫ y, @Relative.Fibres.error R _ ι _ Ω Ω u b _ _ _ _ (S.fibres hb hu c w) B y
      ∂μ.trim hb.1) =
    ∫ y, |((μ.trim hu.1)⟦⋂ i, B i | b⟧) y -
      ∏ i, ((μ.trim hu.1)⟦B i | b⟧) y| ∂μ.trim hu.1 := by
  have hi := @Relative.Fibres.error_integrable R _ ι _ Ω Ω u b _ _ _ _
    (S.fibres hb hu c w) _ B hB
  have hp : Measurable[u] (fun y => ∏ i, ((μ.trim hu.1)⟦B i | b⟧) y) :=
    Finset.univ.measurable_prod (fun i _ => (stronglyMeasurable_condExp.mono h).measurable)
  have hm : StronglyMeasurable[u] (fun y => |((μ.trim hu.1)⟦⋂ i, B i | b⟧) y -
      ∏ i, ((μ.trim hu.1)⟦B i | b⟧) y|) :=
    continuous_abs.comp_stronglyMeasurable ((stronglyMeasurable_condExp.mono h).sub hp.stronglyMeasurable)
  rw [← integral_trim_ae hb.1 hi.aestronglyMeasurable,← integral_trim hu.1 hm]
  apply integral_congr_ae
  filter_upwards [S.kernel_on hb hu h (MeasurableSet.iInter hB),
    ae_all_iff.mpr (fun i => S.kernel_on hb hu h (hB i))] with y he he'
  exact congrArg abs (congrArg₂ (· - ·) he (Finset.prod_congr rfl fun i _ => he' i))


/-- Corollary 2.9 supplies precisely the error estimate for the intermediate
extension after reindexing by the distinct weak components. -/
theorem fibre_mixing [IsAddTorsionFree W]
    (hb : S.Stable b) (hu : S.Stable u) (h : b ≤ u)
    (c w : R →+ R) (i : W →+ R) (hi : ∀ g, g ≠ 0 → S.MixingAlong b u (i g))
    {ι : Type} [Fintype ι] (Q : ι → R[X]) (Q' : ι → W[X])
    (he : ∀ j, ∀ n : ℕ, w ((Q j).eval (n:R)) = i ((Q' j).eval (n:W)))
    (hi' : Function.Injective Q') (hz : ∀ j, (Q' j).eval 0 = 0)
    (A : Set Ω) (hA : MeasurableSet[u] A) :
    @Relative.Fibres.Mixes R _ ι _ Ω Ω u b _ _ _ _ (S.fibres hb hu c w) A Q := by
  let T := S.relative hb hu h i
  have ht := @Mix.Rel.conditional_events Ω u _ W _ T _ ι _ A Q' _
    (S.relative_weak hb hu h i hi) hA hi' hz
  refine ht.congr (fun N => ?_)
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  let B := @Mix.Rel.event Ω u _ W _ T ι A Q' n
  have hm (j : ι) : MeasurableSet[u] (B j) := hu.2 _ hA
  have eq : @Relative.Fibres.weakEvent R _ ι Ω u _ ((S.restrict hu).pair (m:=u) c w)
      A Q n = B := by
    ext j x
    change S.move (c 0 + w ((Q j).eval (n:R))) x ∈ A ↔ S.move (i ((Q' j).eval (n:W))) x ∈ A
    rw [map_zero,zero_add,he]
  rw [eq]
  exact (S.error_eq hb hu h c w B hm).symm

end System
end Progressions.PSZ
