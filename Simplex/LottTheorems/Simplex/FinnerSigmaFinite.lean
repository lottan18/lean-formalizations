import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Fractional Hölder on product σ-finite measure spaces (§6.5)

Marginalize each factor only over the coordinates it uses. Ordinary Hölder
at a single coordinate then composes under Tonelli without a finite-mass assumption.
-/

namespace LottTheorems.Simplex
noncomputable section
open Finset MeasureTheory Function
open scoped ENNReal

private theorem coordinate_holder_sigma {Y J : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (B : Finset J) (active : J → Prop) [DecidablePred active]
    (w : J → ℝ) (hw : ∀ j ∈ B, 0 ≤ w j) (hsum : ∑ j ∈ B.filter active, w j = 1)
    (g : J → Y → ℝ≥0∞) (hg : ∀ j ∈ B, Measurable (g j)) (c : J → ℝ≥0∞)
    (hc : ∀ j ∈ B, ¬active j → ∀ t, g j t = c j) :
    (∫⁻ t, ∏ j ∈ B, (g j t)^(w j) ∂μ) ≤ ∏ j ∈ B, (if active j then ∫⁻ t, g j t ∂μ else c j)^(w j) := by
  classical
  let A := B.filter active
  let C := B.filter (fun j => ¬active j)
  have split (v : J → ℝ≥0∞) :
      (∏ j ∈ B, v j) = (∏ j ∈ A, v j) * ∏ j ∈ C, v j :=
    (Finset.prod_filter_mul_prod_filter_not B active v).symm
  have constC (j : J) (hj : j ∈ C) : ∀ t, g j t = c j := by
    exact hc j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  have prodC (t : Y) : (∏ j ∈ C, (g j t)^(w j)) = ∏ j ∈ C, (c j)^(w j) :=
    Finset.prod_congr rfl fun j hj => by rw [constC j hj]
  calc
    _ = ∫⁻ t, (∏ j ∈ A, (g j t)^(w j)) * ∏ j ∈ C, (c j)^(w j) ∂μ := by
      congr 1
      funext t
      rw [split, prodC]
    _ = (∫⁻ t, ∏ j ∈ A, (g j t)^(w j) ∂μ) * ∏ j ∈ C, (c j)^(w j) :=
      lintegral_mul_const _ (Finset.measurable_fun_prod _ fun j hj =>
        (hg j (Finset.mem_filter.mp hj).1).pow_const _)
    _ ≤ (∏ j ∈ A, (∫⁻ t, g j t ∂μ)^(w j)) * ∏ j ∈ C, (c j)^(w j) := by
      gcongr
      exact ENNReal.lintegral_prod_norm_pow_le A
        (fun j hj => (hg j (Finset.mem_filter.mp hj).1).aemeasurable) hsum
        (fun j hj => hw j (Finset.mem_filter.mp hj).1)
    _ = _ := by
      rw [split (fun j => (if active j then ∫⁻ t, g j t ∂μ else c j)^(w j))]
      congr 1
      · exact Finset.prod_congr rfl fun j hj => by rw [if_pos (Finset.mem_filter.mp hj).2]
      · exact Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.mem_filter.mp hj).2]

/-- Lemma 6.5, fractional Hölder for a finite product of σ-finite measures.
Each factor is integrated on its own coordinate subproduct. -/
theorem product_finner_sigmaFinite {I J : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (B : Finset J) (E : J → Finset I) (w : J → ℝ) (hw : ∀ j ∈ B, 0 ≤ w j)
    (hcover : ∀ i, ∑ j ∈ B.filter (fun j => i ∈ E j), w j = 1)
    (f : (j : J) → (∀ i : E j, X i) → ℝ≥0∞) (hf : ∀ j ∈ B, Measurable (f j)) :
    (∫⁻ x, ∏ j ∈ B, (f j (fun i => x i.val))^(w j) ∂Measure.pi μ) ≤
      ∏ j ∈ B, (∫⁻ y, f j y ∂Measure.pi (fun i : E j => μ i.val))^(w j) := by
  classical
  rcases isEmpty_or_nonempty (∀ i, X i) with _ | hX
  · rw [lintegral_of_isEmpty]; exact zero_le
  let x₀ := Classical.choice hX
  let F (j : J) (x : ∀ i, X i) := f j (fun i => x i.val)
  have hF (j : J) (hj : j ∈ B) : Measurable (F j) :=
    (hf j hj).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply i.val)
  let G (x : ∀ i, X i) := ∏ j ∈ B, (F j x)^(w j)
  have hG : Measurable G := Finset.measurable_fun_prod _ fun j hj => (hF j hj).pow_const _
  have hm (s : Finset I) (x : ∀ i, X i) :
      lmarginal μ s G x ≤ ∏ j ∈ B, (lmarginal μ (s ∩ E j) (F j) x)^(w j) := by
    induction s using Finset.induction_on generalizing x with
    | empty => simp [G]
    | @insert i s hi ih =>
      rw [lmarginal_insert _ hG hi]
      let g (j : J) (t : X i) := lmarginal μ (s ∩ E j) (F j) (Function.update x i t)
      let c (j : J) := lmarginal μ (s ∩ E j) (F j) x
      have hn (j : J) : i ∉ s ∩ E j := fun h => hi (Finset.mem_inter.mp h).1
      have hg (j : J) (hj : j ∈ B) : Measurable (g j) :=
        ((hF j hj).lmarginal μ).comp (measurable_update x)
      have hconst (j : J) (hj : j ∈ B) (he : i ∉ E j) (t : X i) : g j t = c j := by
        have heq : F j ∘ (Function.update · i t) = F j := by
          funext z
          apply congrArg (f j)
          funext k
          exact Function.update_of_ne (show k.val ≠ i from fun eq => he (eq ▸ k.property)) _ _
        change lmarginal μ (s ∩ E j) (F j) (update x i t) = _
        rw [lmarginal_update_of_notMem (hF j hj) (hn j), heq]
      calc
        _ ≤ ∫⁻ t, ∏ j ∈ B, (g j t)^(w j) ∂μ i := lintegral_mono fun t => ih _
        _ ≤ _ := (coordinate_holder_sigma (μ i) B (fun j => i ∈ E j) w hw (hcover i)
          g hg c hconst).trans_eq (Finset.prod_congr rfl fun j hj => by
            by_cases he : i ∈ E j
            · rw [if_pos he, Finset.insert_inter_of_mem he, lmarginal_insert _ (hF j hj) (hn j)]
            · rw [if_neg he, Finset.insert_inter_of_notMem he])
  have hlocal (j : J) :
      lmarginal μ (E j) (F j) x₀ = ∫⁻ y, f j y ∂Measure.pi (fun i : E j => μ i.val) := by
    unfold lmarginal
    apply lintegral_congr
    intro y
    apply congrArg (f j)
    funext i
    simp [Function.updateFinset, i.property]
  simpa only [lmarginal_univ, Finset.univ_inter, hlocal, G, F] using hm Finset.univ x₀

end
end LottTheorems.Simplex
