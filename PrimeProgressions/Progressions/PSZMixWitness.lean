import Progressions.PSZMixJoint
import Progressions.PSZMixLaw

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace Classical ENNReal
noncomputable section
namespace Progressions.PSZ.Mix.Rel

variable {Ω : Type*} {u : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ) {F G : Ω × Ω → ℝ} {r : R} {C : ℝ}


variable [IsProbabilityMeasure μ] [StandardBorelSpace Ω]



variable (u) in
/-- The obstruction in one direction, retaining the intermediate factor.
This is definitionally the negation of the directional mixing condition
for the ambient action. -/
def Fails (r : R) : Prop :=
  ¬ ∀ f : Ω → ℝ, Measurable[u] f → Good μ f → T.proj f =ᵐ[μ] 0 → MixesAlong T r f

omit [StandardBorelSpace Ω] [IsProbabilityMeasure μ] in
lemma mixes_congr {f g : Ω → ℝ} (e : f =ᵐ[μ] g) (h : MixesAlong T r f) :
    MixesAlong T r g := by
  refine h.congr fun N => ?_
  apply congrArg (av N)
  funext n
  have he : T.act (n • r) f =ᵐ[μ] T.act (n • r) g :=
    (T.inv _).quasiMeasurePreserving.ae e
  exact integral_congr_ae ((condExp_congr_ae (m:=T.base) (e.mul he)).fun_comp abs)

omit [StandardBorelSpace Ω] [IsProbabilityMeasure μ] in
theorem fails_bounded (hw : Fails u T r) :
    ∃ (φ : Ω → ℝ) (B : ℝ), 1 ≤ B ∧ Measurable[u] φ ∧ (∀ x, |φ x| ≤ B) ∧
      T.proj φ =ᵐ[μ] 0 ∧ ¬ MixesAlong T r φ := by
  unfold Fails at hw
  push Not at hw
  obtain ⟨f,hf,⟨_,B,hB,hb⟩,hz,h⟩ := hw
  let φ := fun x => if |f x| ≤ B then f x else 0
  have he : φ =ᵐ[μ] f := Eventually.mono hb fun _ hx => if_pos hx
  refine ⟨φ,B,hB,?_,?_,(condExp_congr_ae he).trans hz,fun hh => h (mixes_congr T he hh)⟩
  · let : MeasurableSpace Ω := u
    have hm : Measurable[u] fun x => |f x| := by simpa [Real.norm_eq_abs] using hf.norm
    exact Measurable.ite (measurableSet_le hm measurable_const) hf measurable_const
  intro x
  unfold φ
  split
  · assumption
  · rw [abs_zero]; exact zero_le_one.trans hB

omit m [StandardBorelSpace Ω] [IsProbabilityMeasure μ] in
lemma tensor_meas {φ : Ω → ℝ} (hf : Measurable[u] φ) : Measurable[u.prod u] (tensor φ φ) := by
  let : MeasurableSpace Ω := u
  exact (hf.comp measurable_fst).mul (hf.comp measurable_snd)

/-- A failure of relative weak mixing produces a bounded invariant
kernel in the prescribed intermediate factor. The kernel has positive
correlation with the square tensor of a centered observable, and the
convolution with that same observable is not a base function. -/
theorem witness_of_not_mixing (hu : u ≤ m) (hm : Measurable[u,u] (T.move r))
    (hw : Fails u T r) :
    ∃ (φ : Ω → ℝ) (B : ℝ) (F : Ω × Ω → ℝ),
      1 ≤ B ∧ Measurable[u] φ ∧ (∀ x, |φ x| ≤ B) ∧ T.proj φ =ᵐ[μ] 0 ∧
      Measurable[u.prod u] F ∧ (∀ z, |F z| ≤ B^2) ∧
      r ∈ fixed T F ∧ Projects T r (tensor φ φ) F ∧
      0 < ⟪hilb T.square F,hilb T.square (tensor φ φ)⟫ ∧
      ∀ g, Measurable[T.base] g → ¬ convolution T F φ =ᵐ[μ] g := by
  obtain ⟨φ,B,hB,hφ,hb,hz,hfail⟩ := fails_bounded T hw
  have hf : Good μ φ := good_bounded (hφ.mono hu le_rfl) hb
  have hbound (z : Ω × Ω) : |tensor φ φ z| ≤ B^2 := by
    rw [tensor,abs_mul,sq]
    exact mul_le_mul (hb _) (hb _) (abs_nonneg _) (zero_le_one.trans hB)
  obtain ⟨F,hF,hC,hr,_,hp⟩ := projection_exists T hu hm (tensor_meas hφ) hbound
  have hpos := hp.positive hf hfail
  refine ⟨φ,B,F,hB,hφ,hb,hz,hF,hC,hr,hp,hpos,?_⟩
  rw [real_inner_comm] at hpos
  exact convolution_nonbase T (hF.mono (prod_le hu) le_rfl) hC (hφ.mono hu le_rfl) hb hz hpos

end Progressions.PSZ.Mix.Rel
