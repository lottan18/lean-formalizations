import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Progressions.PSZCorrespondence

open MeasureTheory Set Filter MeasurableSpace
open scoped ENNReal NNReal symmDiff
noncomputable section
namespace Progressions.PSZ
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! Approximation in a chain of factors and local density.
The Hahn decomposition is used on a restriction to an earlier factor.
This avoids a uniform lower bound for recurrence along the chain. -/

def ringOf (c : Set (MeasurableSpace Ω)) : Set (Set Ω) :=
  {E | ∃ b ∈ c, MeasurableSet[b] E}

omit m in
theorem generate_ringOf (c : Set (MeasurableSpace Ω)) :
    sSup c = generateFrom (ringOf c) := by
  refine le_antisymm (sSup_le ?_) (generateFrom_le ?_)
  · intro b hb E hE
    exact measurableSet_generateFrom (show E ∈ ringOf c from ⟨b,hb,hE⟩)
  · rintro E ⟨b,hb,hE⟩
    exact le_sSup hb E hE

theorem chain_approximates {c : Set (MeasurableSpace Ω)}
    (hc : IsChain (· ≤ ·) c) (hn : c.Nonempty) (hm : sSup c ≤ m)
    {E : Set Ω} (hE : MeasurableSet[sSup c] E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b ∈ c, ∃ B : Set Ω, MeasurableSet[b] B ∧ μ.real (B ∆ E) < δ := by
  obtain ⟨u,hu⟩ := hn
  have hr : IsSetRing (ringOf c) := by
    refine ⟨⟨u,hu,MeasurableSet.empty⟩,?_,?_⟩
    · rintro A B ⟨a,ha,hA⟩ ⟨b,hb,hB⟩
      obtain ⟨v,hv,hav,hbv⟩ := hc.directedOn a ha b hb
      exact ⟨v,hv,(show MeasurableSet[v] A from hav A hA).union (hbv B hB)⟩
    · rintro A B ⟨a,ha,hA⟩ ⟨b,hb,hB⟩
      obtain ⟨v,hv,hav,hbv⟩ := hc.directedOn a ha b hb
      exact ⟨v,hv,(show MeasurableSet[v] A from hav A hA).diff (hbv B hB)⟩
  have hu' : (univ : Set Ω) ∈ ringOf c := ⟨u,hu,MeasurableSet.univ⟩
  let : MeasurableSpace Ω := sSup c
  obtain ⟨B,⟨b,hb,hB⟩,hsmall⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ:=μ.trim hm) hr ⟨{univ},countable_singleton _, singleton_subset_iff.mpr hu', by simp⟩
    (generate_ringOf c) hE (ENNReal.ofReal_pos.mpr hδ)
  have hB' : MeasurableSet[sSup c] B := le_sSup hb B hB
  rw [trim_measurableSet_eq hm (hB'.symmDiff hE)] at hsmall
  exact ⟨b,hb,B,hB, (ENNReal.toReal_lt_of_lt_ofReal hsmall)⟩


/-- On a positive subpiece, the relative error estimate holds on every subset
visible in the factor. -/
private lemma localize {σ τ : Measure Ω} [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    {ε : ℝ} (hε : 0 < ε) {B : Set Ω} (hB : MeasurableSet B)
    (h : σ.real B < ε * τ.real B) :
    ∃ A : Set Ω, MeasurableSet A ∧ 0 < τ.real A ∧
      ∀ C ⊆ A, MeasurableSet C → σ.real C ≤ ε * τ.real C := by
  let v := σ.toSignedMeasure - ε • τ.toSignedMeasure
  have hv (C : Set Ω) (hC : MeasurableSet C) :
      v C = σ.real C - ε * τ.real C := by
    rw [show v = _ from rfl,sub_apply,smul_apply,
      Measure.toSignedMeasure_apply_measurable hC,Measure.toSignedMeasure_apply_measurable hC,
      smul_eq_mul]
  have hvb : v B < 0 := by rw [hv B hB]; exact sub_neg.mpr h
  obtain ⟨A,hA,_,hn,hneg⟩ := SignedMeasure.exists_subset_restrict_nonpos hvb
  rw [hv A hA] at hneg
  refine ⟨A,hA,?_,?_⟩
  · exact pos_of_mul_pos_right (lt_of_le_of_lt measureReal_nonneg (sub_neg.mp hneg)) hε.le
  intro C hsub hC
  have hle := v.nonpos_of_restrict_le_zero (v.restrict_le_zero_subset hA hsub hn)
  rw [hv C hC] at hle
  exact sub_nonpos.mp hle

def DenseOn (μ : Measure Ω) (b : MeasurableSpace Ω) (E A : Set Ω) (ε : ℝ) :=
  MeasurableSet[b] A ∧ 0 < μ.real A ∧
    ∀ C ⊆ A, MeasurableSet[b] C → μ.real (C \ E) ≤ ε * μ.real C

theorem dense_of_close {b : MeasurableSpace Ω} (hb : b ≤ m) {E B : Set Ω}
    (hB : MeasurableSet[b] B) {ε : ℝ} (he : 0 < ε)
    (h : μ.real (B \ E) < ε * μ.real B) :
    ∃ A, DenseOn (m:=m) μ b E A ε := by
  have h₁ (C) (hC : MeasurableSet[b] C) :
      ((μ.restrict Eᶜ).trim hb).real C = μ.real (C \ E) := by
    rw [measureReal_def,trim_measurableSet_eq hb hC,Measure.restrict_apply (hb C hC)]
    rfl
  have h₂ (C) (hC : MeasurableSet[b] C) :
      (μ.trim hb).real C = μ.real C := by
    rw [measureReal_def,trim_measurableSet_eq hb hC];rfl
  rw [← h₁ B hB,← h₂ B hB] at h
  obtain ⟨A,hA,hp,hd⟩ := localize he hB h
  refine ⟨A,hA,by rwa [h₂ A hA] at hp,fun C hs hc => ?_⟩
  rw [← h₁ C hc,← h₂ C hc]
  exact hd C hs hc


/-- A high-density piece in a single member of the chain. -/
theorem dense_on_chain {c : Set (MeasurableSpace Ω)}
    (hc : IsChain (· ≤ ·) c) (hn : c.Nonempty) (hm : sSup c ≤ m)
    {E : Set Ω} (hE : MeasurableSet[sSup c] E) (hp : 0 < μ.real E)
    {ε : ℝ} (he : 0 < ε) :
    ∃ b ∈ c, ∃ A, DenseOn (m:=m) μ b E A ε := by
  have hd : 0 < min (μ.real E / 2) (ε * (μ.real E / 2)) := by positivity
  obtain ⟨b,hb,B,hB,he'⟩ := chain_approximates (μ:=μ) hc hn hm hE hd
  refine ⟨b,hb,dense_of_close (m:=m) (μ:=μ) (le_trans (le_sSup hb) hm) hB he ?_⟩
  have h₁ : E ⊆ B ∪ (B ∆ E) := by rw [symmDiff_def]; tauto_set
  have h₂ : B \ E ⊆ B ∆ E := by rw [symmDiff_def]; exact subset_union_left
  obtain ⟨hs,ht⟩ := lt_min_iff.mp he'
  have hle : μ.real E ≤ μ.real B + μ.real (B ∆ E) :=
    le_trans (measureReal_mono h₁) (measureReal_union_le _ _)
  exact lt_of_le_of_lt (measureReal_mono h₂)
    (ht.trans_le (mul_le_mul_of_nonneg_left (by linarith) he.le))

end Progressions.PSZ

