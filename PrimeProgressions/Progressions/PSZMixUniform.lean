import Progressions.PSZMixTemplates

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace Classical ENNReal
noncomputable section
namespace Progressions.PSZ.Mix.Rel

variable {Ω : Type*} {u : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ) {F G : Ω × Ω → ℝ} {r : R} {C : ℝ}


variable [IsProbabilityMeasure μ] [StandardBorelSpace Ω]




variable {φ : Ω → ℝ} {B : ℝ} {H : AddSubgroup R}

lemma translated_pair (hφ : Good μ φ) (g k : R) :
    ⟪hilb T.square (tensor φ φ ∘ T.diag k),hilb T.square (tensor φ φ)⟫ =
      ‖hilb μ (T.proj (T.act g φ * T.act (k+g) φ))‖^2 := by
  have he : (tensor φ φ ∘ T.diag k) ∘ T.diag g = tensor φ φ ∘ T.diag (k+g) := by
    ext z; simp only [Function.comp_apply,diag_add]
  rw [← diag_pair T (s:=g) ((hφ.tensor T hφ).comp (square_inv T k)) (hφ.tensor T hφ),
    he,diag_tensor,diag_tensor,square_pair T (hφ.act T g) (hφ.act T (k+g))]

lemma compare_test {K : ℕ} {ψ : Fin K → Ω → ℝ} {χ : Ω → Fin K}
    (hφ : Good μ φ) (hb : Bdd μ φ B)
    (hψ : ∀ i, Good μ (ψ i)) (hχ : Measurable[T.base] χ) (g k : R) :
    ⟪hilb T.square (tensor φ φ ∘ T.diag k),hilb T.square (tensor φ φ)⟫ ≤
      ⟪hilb T.square (tensor φ φ ∘ T.diag (k+g)),∑ i, hilb T.square (tensor (ψ i) (ψ i))⟫
      + 2*B^3*l1 μ (T.act g φ - select ψ χ) := by
  rw [translated_pair T hφ g k,inner_sum,diag_tensor]
  refine (square_error T (hφ.act T g) (hφ.act T (k+g))
    (good_select hψ (hχ.mono T.le le_rfl)) (hb.act T g) (hb.act T (k+g))).trans ?_
  apply add_le_add_left
  apply (select_square_le T hψ hχ (hφ.act T (k+g))).trans
  exact le_of_eq (sum_congr rfl (fun i _ => (square_pair T (hψ i) (hφ.act T _)).symm))

variable {T}

/-- Test all translates by one finite sum of square tensors. The error
only uses the L¹ approximation of the original centered observable. -/
theorem Projects.uniform_test (hp : Projects T r (tensor φ φ) F) (hφ : Good μ φ)
    (hb : Bdd μ φ B) (hB : 1 ≤ B) (hF : Good T.square F)
    (hpos : 0 < ⟪hilb T.square F,hilb T.square (tensor φ φ)⟫)
    (ht : Templates T H φ) :
    ∃ (v : Lp ℝ 2 T.square) (b : ℝ), 0 < b ∧
      ∀ g ∈ H, b ≤ ⟪hilb T.square (F ∘ T.diag g),v⟫ := by
  let a := ⟪hilb T.square F,hilb T.square (tensor φ φ)⟫
  have ha : 0 < a := hpos
  have hB' : 0 < B := zero_lt_one.trans_le hB
  let ε := a / (4*B^3)
  obtain ⟨K,ψ,hψ,ht'⟩ := ht ε (by unfold ε; positivity)
  let v := ∑ i, hilb T.square (tensor (ψ i) (ψ i))
  refine ⟨v,a/2,by positivity,?_⟩
  intro g hg
  obtain ⟨χ,hχ,happrox⟩ := ht' g hg
  have he : 2*B^3*l1 μ (T.act g φ - select ψ χ) ≤ a/2 := by
    apply (mul_le_mul_of_nonneg_left happrox (show (0:ℝ) ≤ 2*B^3 by positivity)).trans
    unfold ε
    apply le_of_eq
    field_simp
    ring
  have hL : Tendsto (fun N => av N fun n =>
      ⟪hilb T.square (tensor φ φ ∘ T.diag (n • r)),hilb T.square (tensor φ φ)⟫) atTop
      (𝓝 a) := by
    unfold Projects at hp
    simpa only [av_inner] using hp.inner (𝕜:=ℝ)
      (tendsto_const_nhds (x:=hilb T.square (tensor φ φ)))
  have hR := (hp.shifted_test (hφ.tensor T hφ) hF g v).add_const (a/2)
  have hle : a ≤ ⟪hilb T.square (F ∘ T.diag g),v⟫ + a/2 := by
    apply le_of_tendsto_of_tendsto hL hR
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hc : ∀ n : ℕ, ⟪hilb T.square (tensor φ φ ∘ T.diag (n • r)),
        hilb T.square (tensor φ φ)⟫ ≤
        ⟪hilb T.square (tensor φ φ ∘ T.diag (n • r + g)),v⟫ + a/2 :=
      fun n => (compare_test T hφ hb hψ hχ g _).trans (add_le_add_right he _)
    simpa only [av_add,av_const hN] using av_mono (N:=N) (fun n _ => hc n)
  linarith

/-- Joint compactness obstruction. Starting with the failure of
relative mixing in one additional direction, project onto the original
compact group as well. -/
theorem joint_witness (T : System R μ) (hH : H.FG) (hu : u ≤ m)
    (hm : ∀ g ∈ H, Measurable[u,u] (T.move g)) (hr : Measurable[u,u] (T.move r))
    (hw : Fails u T r)
    (ht : ∀ φ : Ω → ℝ, Measurable[u] φ → ∀ B : ℝ, 1 ≤ B →
      (∀ x, |φ x| ≤ B) → Templates T H φ) :
    ∃ (φ : Ω → ℝ) (B : ℝ) (F : Ω × Ω → ℝ),
      1 ≤ B ∧ Measurable[u] φ ∧ (∀ x, |φ x| ≤ B) ∧ T.proj φ =ᵐ[μ] 0 ∧
      Measurable[u.prod u] F ∧ (∀ z, |F z| ≤ B^2) ∧ H ≤ fixed T F ∧ r ∈ fixed T F ∧
      ∀ g, Measurable[T.base] g → ¬ convolution T F φ =ᵐ[μ] g := by
  obtain ⟨φ,B,F,hB,hφ,hb,hz,hF,hC,hrF,hp,hpos,_⟩ := witness_of_not_mixing T hu hr hw
  have hφ' : Good μ φ := good_bounded (hφ.mono hu le_rfl) hb
  have hF' : Good T.square F := good_bounded (hF.mono (prod_le hu) le_rfl) hC
  obtain ⟨v,b,hb',hV⟩ := hp.uniform_test hφ' (Eventually.of_forall hb) hB hF' hpos
    (ht φ hφ B hB hb)
  obtain ⟨G,hG,hG',hHG,hrG,hn⟩ := joint_nonbase T hH hu hm hφ hb hz hF hC hrF hp hb' hV
  exact ⟨φ,B,G,hB,hφ,hb,hz,hG,hG',hHG,hrG,hn⟩

end Progressions.PSZ.Mix.Rel
