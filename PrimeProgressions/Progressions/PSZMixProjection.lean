import Progressions.PSZMixSquare
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace Classical ENNReal
noncomputable section
namespace Progressions.PSZ.Mix.Rel

/-! The von Neumann averages of a bounded kernel. We choose a measurable
pointwise representative by a subsequence and set it equal to zero off
the convergence set. This keeps every translation symmetry pointwise. -/

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {C : ℝ}
  {f : Ω → ℝ}

lemma good_bounded (hf : Measurable f) (h : ∀ x, |f x| ≤ C) : Good μ f :=
  ⟨hf,max 1 C,le_max_left _ _,Eventually.of_forall fun x => (h x).trans (le_max_right _ _)⟩

lemma Good.comp {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {p : Ω' → Ω}
    (h : Good μ f) (hp : MeasurePreserving p ν μ) : Good ν (f ∘ p) := by
  obtain ⟨hf,B,hB,h⟩ := h
  exact ⟨hf.comp hp.measurable,B,hB,hp.quasiMeasurePreserving.ae h⟩

def seqLimit (v : ℕ → ℝ) :=
  if ∃ c, Tendsto v atTop (𝓝 c) then limsup v atTop else 0

lemma seqLimit_eq {v : ℕ → ℝ} {c : ℝ} (h : Tendsto v atTop (𝓝 c)) : seqLimit v = c :=
  (if_pos (show ∃ c, Tendsto v atTop (𝓝 c) from ⟨c,h⟩)).trans h.limsup_eq

lemma seqLimit_congr {v w : ℕ → ℝ}
    (h : Tendsto (fun n => dist (v n) (w n)) atTop (𝓝 0)) :
    seqLimit v = seqLimit w := by
  by_cases hv : ∃ c, Tendsto v atTop (𝓝 c)
  · obtain ⟨c,hc⟩ := hv
    rw [seqLimit_eq hc,seqLimit_eq (hc.congr_dist h)]
  · have hw : ¬ ∃ c, Tendsto w atTop (𝓝 c) := by
      rintro ⟨c,hc⟩
      exact hv ⟨c,hc.congr_dist (by simpa only [dist_comm] using h)⟩
    simp [seqLimit,hv,hw]

lemma seqLimit_bound {v : ℕ → ℝ} (h : ∀ᶠ n in atTop, |v n| ≤ C) : |seqLimit v| ≤ C := by
  by_cases hv : ∃ c, Tendsto v atTop (𝓝 c)
  · obtain ⟨c,hc⟩ := hv
    rw [seqLimit_eq hc]
    exact le_of_tendsto hc.abs h
  · rw [seqLimit,if_neg hv,abs_zero]
    obtain ⟨n,hn⟩ := h.exists
    exact (abs_nonneg _).trans hn

lemma measurable_seqLimit {v : ℕ → Ω → ℝ} (hv : ∀ n, Measurable (v n)) :
    Measurable fun x => seqLimit (fun n => v n x) :=
  Measurable.ite (measurableSet_exists_tendsto (l:=atTop) hv)
    (Measurable.limsup hv) measurable_const

variable [IsProbabilityMeasure μ]

lemma hilb_coe (hf : Good μ f) : ⇑(hilb μ f) =ᵐ[μ] f := by
  rw [hilb,dif_pos hf.lp]
  exact hf.lp.coeFn_toLp

lemma hilb_comp (hf : Good μ f) {p : Ω → Ω} (hp : MeasurePreserving p μ μ) :
    Lp.compMeasurePreserving p hp (hilb μ f) = hilb μ (f ∘ p) := by
  rw [hilb,hilb,dif_pos hf.lp,dif_pos (hf.comp hp).lp]
  exact Lp.toLp_compMeasurePreserving hf.lp hp

lemma hilb_av_coe {v : ℕ → Ω → ℝ} (hv : ∀ n, Good μ (v n)) (N : ℕ) :
    ⇑(av N (fun n => hilb μ (v n))) =ᵐ[μ] fun x => av N (fun n => v n x) := by
  let u n := hilb μ (v n)
  have he : ∀ᵐ x ∂μ, ∀ n, (u n) x = v n x := ae_all_iff.mpr fun n => hilb_coe (hv n)
  filter_upwards [he,Lp.coeFn_finsetSum (range N) u,
    Lp.coeFn_smul ((N:ℝ)⁻¹) (∑ n ∈ range N, u n)] with x hx hs hm
  change (↑((N:ℝ)⁻¹ • ∑ n ∈ range N, u n) : Ω → ℝ) x = _
  rw [hm,Pi.smul_apply,hs,Finset.sum_apply]
  simp only [av,hx]

/-- A strongly convergent sequence of averages has a subsequence
converging almost everywhere to an explicit measurable representative. -/
lemma hilb_limit {v : ℕ → Ω → ℝ} (hv : ∀ n, Good μ (v n))
    {L : Lp ℝ 2 μ} (h : Tendsto (fun N => av N (fun n => hilb μ (v n))) atTop (𝓝 L)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (fun x => seqLimit fun i => av (σ i) (fun n => v n x)) =ᵐ[μ] ⇑L := by
  obtain ⟨σ,hσ,he⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine ⟨σ,hσ,?_⟩
  have hh : ∀ᵐ x ∂μ, ∀ N, (av N (fun n => hilb μ (v n))) x = av N (fun n => v n x) :=
    ae_all_iff.mpr fun N => hilb_av_coe hv N
  filter_upwards [hh,he] with x hx hx'
  exact seqLimit_eq (hx'.congr (fun i => hx _))

lemma hilb_ergodic {p : Ω → Ω} (hp : MeasurePreserving p μ μ) (hf : Good μ f) :
    ∃ L : Lp ℝ 2 μ,
      Tendsto (fun N => av N (fun n => hilb μ (f ∘ p^[n]))) atTop (𝓝 L) := by
  let A := Lp.compMeasurePreservingₗᵢ (E:=ℝ) (p:=2) ℝ p hp
  have h := A.toContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection
    A.norm_toContinuousLinearMap_le (hilb μ f)
  refine ⟨_,h.congr fun N => ?_⟩
  change (N:ℝ)⁻¹ • ∑ n ∈ range N, (Lp.compMeasurePreserving p hp)^[n] (hilb μ f) = _
  unfold av
  congr 1
  apply sum_congr rfl
  intro n _
  rw [Lp.compMeasurePreserving_iterate,hilb_comp hf]

end Progressions.PSZ.Mix.Rel
