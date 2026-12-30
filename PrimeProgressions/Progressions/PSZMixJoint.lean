import Progressions.PSZMixPairing
import Mathlib.GroupTheory.Finiteness

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace Classical ENNReal
noncomputable section
namespace Progressions.PSZ.Mix.Rel

variable {Ω : Type*} {u : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ) {F G : Ω × Ω → ℝ} {r : R} {C : ℝ}


variable [IsProbabilityMeasure μ] [StandardBorelSpace Ω]


/-- The convolution of an invariant kernel with the original centered
observable detects any nonzero square-tensor correlation. -/
lemma tensor_pair_convolution {φ : Ω → ℝ} (hF : Good T.square F) (hφ : Good μ φ) :
    ⟪hilb T.square (tensor φ φ),hilb T.square F⟫ =
      mean μ (φ * convolution T F φ) := by
  rw [hilb_pair (hφ.tensor T hφ) hF,square_integral T (hF.mul (hφ.tensor T hφ)).int]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.mul_apply,tensor,convolution,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => mul_left_comm _ _ _

lemma convolution_bound {φ : Ω → ℝ} {B : ℝ} (hF : ∀ z, |F z| ≤ C)
    (hφ : ∀ x, |φ x| ≤ B) (x : Ω) : |convolution T F φ x| ≤ C*B := by
  rw [convolution,← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ:=T.law x)
    (f:=fun y => F (x,y) * φ y) (C:=C*B)
  rw [probReal_univ,mul_one] at h
  apply h
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hF _) (hφ _) (abs_nonneg _) ((abs_nonneg _).trans (hF (x,y)))

lemma convolution_nonbase {φ : Ω → ℝ} {B : ℝ} (hF : Measurable F)
    (hb : ∀ z, |F z| ≤ C) (hφ : Measurable φ) (hc : ∀ x, |φ x| ≤ B)
    (hz : T.proj φ =ᵐ[μ] 0)
    (hp : 0 < ⟪hilb T.square (tensor φ φ),hilb T.square F⟫) :
    ∀ g, Measurable[T.base] g → ¬ convolution T F φ =ᵐ[μ] g := by
  intro g hg he
  have hf : Good μ φ := good_bounded hφ hc
  have hG : Good μ g := by
    refine ⟨hg.mono T.le le_rfl,max 1 (C*B),le_max_left _ _,?_⟩
    unfold Bdd
    filter_upwards [he] with x hx
    rw [← hx]
    exact (convolution_bound T hb hc x).trans (le_max_right _ _)
  have h1 : mean μ (φ * convolution T F φ) = mean μ (φ*g) :=
    integral_congr_ae (EventuallyEq.rfl.mul he)
  have h2 : mean μ (T.proj φ * g) = mean μ (0*g) :=
    integral_congr_ae (hz.mul EventuallyEq.rfl)
  rw [tensor_pair_convolution T (good_bounded hF hb) hf,h1,mean_proj T hf hG hg,h2,zero_mul,
    mean] at hp
  simp only [Pi.zero_apply,integral_zero] at hp
  exact lt_irrefl 0 hp

/-- Project successively on generators of a finitely generated group.
A common lower bound for all translated test pairings persists.
For any invariant test kernel, the pairing is unchanged. -/
theorem joint_projection {H : AddSubgroup R} (hH : H.FG)
    (hu : u ≤ m) (hm : ∀ r ∈ H, Measurable[u,u] (T.move r))
    (hF : Measurable[u.prod u] F) (hb : ∀ z, |F z| ≤ C)
    {v : Lp ℝ 2 T.square} {b : ℝ}
    (hv : ∀ g ∈ H, b ≤ ⟪hilb T.square (F ∘ T.diag g), v⟫) :
    ∃ G : Ω × Ω → ℝ, Measurable[u.prod u] G ∧ (∀ z, |G z| ≤ C) ∧
      H ≤ fixed T G ∧ fixed T F ≤ fixed T G ∧
      b ≤ ⟪hilb T.square G, v⟫ ∧
      ∀ V, Good T.square V → H ≤ fixed T V →
        ⟪hilb T.square G,hilb T.square V⟫ = ⟪hilb T.square F,hilb T.square V⟫ := by
  have step (s : Finset R) (hs : ∀ g ∈ s, g ∈ H) :
      ∃ G : Ω × Ω → ℝ, Measurable[u.prod u] G ∧ (∀ z, |G z| ≤ C) ∧
        (∀ g ∈ s, g ∈ fixed T G) ∧ fixed T F ≤ fixed T G ∧
        (∀ g ∈ H, b ≤ ⟪hilb T.square (G ∘ T.diag g),v⟫) ∧
        ∀ V, Good T.square V → H ≤ fixed T V →
          ⟪hilb T.square G,hilb T.square V⟫ = ⟪hilb T.square F,hilb T.square V⟫ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨F,hF,hb,by simp,le_rfl,hv,fun _ _ _ => rfl⟩
    | @insert a s _ ih =>
      obtain ⟨K,hK,hbK,hk,hsK,hvK,htK⟩ := ih (fun g hg => hs g (mem_insert_of_mem hg))
      have ha := hs _ (mem_insert_self a s)
      obtain ⟨G,hG,hbG,hGa,hKG,hp⟩ := projection_exists T hu (hm a ha) hK hbK
      have hK' : Good T.square K := good_bounded (hK.mono (prod_le hu) le_rfl) hbK
      have hG' : Good T.square G := good_bounded (hG.mono (prod_le hu) le_rfl) hbG
      refine ⟨G,hG,hbG,?_,hsK.trans hKG,?_,?_⟩
      · intro g hg
        rcases mem_insert.mp hg with rfl|hg
        · exact hGa
        · exact hKG (hk g hg)
      · intro g hg
        apply ge_of_tendsto (hp.shifted_test hK' hG' g v)
        filter_upwards [eventually_gt_atTop 0] with N hN
        exact (av_const hN b).symm.trans_le (av_mono (fun n _ =>
          hvK _ (H.add_mem (H.nsmul_mem ha n) hg)))
      · intro V hV hVH
        exact (hp.fixed_test hK' hV (hVH ha)).trans (htK V hV hVH)
  obtain ⟨s,hs⟩ := hH
  obtain ⟨G,hG,hbG,hg,hFG,hvG,htG⟩ := step s (by
    intro g hg; rw [← hs]; exact AddSubgroup.subset_closure hg)
  refine ⟨G,hG,hbG,?_,hFG,?_,htG⟩
  · rw [← hs]
    rw [AddSubgroup.closure_le]
    exact fun g hg' => hg g hg'
  · have he : G ∘ T.diag 0 = G := funext fun z => by simp
    simpa only [he] using hvG 0 H.zero_mem

/-- If the translates of the first projection have a common positive
test pairing, the joint invariant projection detects the original
centered observable as well. -/
theorem joint_nonbase {φ : Ω → ℝ} {B : ℝ} {H : AddSubgroup R} (hH : H.FG)
    (hu : u ≤ m) (hm : ∀ r ∈ H, Measurable[u,u] (T.move r))
    (hφ : Measurable[u] φ) (hc : ∀ x, |φ x| ≤ B) (hz : T.proj φ =ᵐ[μ] 0)
    (hF : Measurable[u.prod u] F) (hb : ∀ z, |F z| ≤ C)
    (hr : r ∈ fixed T F) (hp : Projects T r (tensor φ φ) F)
    {v : Lp ℝ 2 T.square} {b : ℝ} (hpos : 0 < b)
    (hv : ∀ g ∈ H, b ≤ ⟪hilb T.square (F ∘ T.diag g), v⟫) :
    ∃ G : Ω × Ω → ℝ, Measurable[u.prod u] G ∧ (∀ z, |G z| ≤ C) ∧
      H ≤ fixed T G ∧ r ∈ fixed T G ∧
      ∀ g, Measurable[T.base] g → ¬ convolution T G φ =ᵐ[μ] g := by
  obtain ⟨G,hG,hbG,hs,hFG,hvG,ht⟩ := joint_projection T hH hu hm hF hb hv
  have hrG := hFG hr
  refine ⟨G,hG,hbG,hs,hrG,convolution_nonbase T (hG.mono (prod_le hu) le_rfl)
    hbG (hφ.mono hu le_rfl) hc hz ?_⟩
  have hg : Good T.square G := good_bounded (hG.mono (prod_le hu) le_rfl) hbG
  have hf : Good μ φ := good_bounded (hφ.mono hu le_rfl) hc
  rw [← hp.fixed_test (hf.tensor T hf) hg hrG,← ht G hg hs,real_inner_self_eq_norm_sq]
  have hne : hilb T.square G ≠ 0 := by
    intro h
    rw [h,inner_zero_left] at hvG
    exact hpos.not_ge hvG
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

end Progressions.PSZ.Mix.Rel
