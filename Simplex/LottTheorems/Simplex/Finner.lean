import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Fractional Hölder on product probability spaces (§6.5)

At each coordinate, ordinary multiple Hölder acts on precisely the factors
depending on that coordinate. All remaining factors are constant there.
-/

namespace LottTheorems.Simplex
noncomputable section
open Finset MeasureTheory Function
open scoped ENNReal

private theorem coordinate_holder {Y J : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] (B : Finset J) (active : J → Prop) [DecidablePred active]
    (w : J → ℝ) (hw : ∀ j ∈ B, 0 ≤ w j) (hsum : ∑ j ∈ B.filter active, w j = 1)
    (g : J → Y → ℝ≥0∞) (hg : ∀ j ∈ B, Measurable (g j)) (c : J → ℝ≥0∞)
    (hc : ∀ j ∈ B, ¬active j → ∀ t, g j t = c j) :
    (∫⁻ t, ∏ j ∈ B, (g j t)^(w j) ∂μ) ≤ ∏ j ∈ B, (∫⁻ t, g j t ∂μ)^(w j) := by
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
  have intC (j : J) (hj : j ∈ C) : (∫⁻ t, g j t ∂μ) = c j := by
    simp only [constC j hj, lintegral_const, measure_univ, mul_one]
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
      rw [split (fun j => (∫⁻ t, g j t ∂μ)^(w j))]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by rw [intC j hj]

/-- Fractional Hölder for an exact fractional cover of a product probability
space. Each factor may only depend on its assigned coordinates. -/
theorem product_finner {I J : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, Nonempty (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (B : Finset J) (E : J → Finset I)
    (w : J → ℝ) (hw : ∀ j ∈ B, 0 ≤ w j)
    (hcover : ∀ i, ∑ j ∈ B.filter (fun j => i ∈ E j), w j = 1)
    (f : J → (∀ i, X i) → ℝ≥0∞) (hf : ∀ j ∈ B, Measurable (f j))
    (hdep : ∀ j ∈ B, ∀ i ∉ E j, ∀ x y, f j (Function.update x i y) = f j x) :
    (∫⁻ x, ∏ j ∈ B, (f j x)^(w j) ∂Measure.pi μ) ≤
      ∏ j ∈ B, (∫⁻ x, f j x ∂Measure.pi μ)^(w j) := by
  classical
  let F (x : ∀ i, X i) := ∏ j ∈ B, (f j x)^(w j)
  have hF : Measurable F := Finset.measurable_fun_prod _ (fun j hj => (hf j hj).pow_const _)
  have hm (s : Finset I) (x : ∀ i, X i) :
      lmarginal μ s F x ≤ ∏ j ∈ B, (lmarginal μ s (f j) x)^(w j) := by
    induction s using Finset.induction_on generalizing x with
    | empty => simp [F]
    | @insert i s hi ih =>
      rw [lmarginal_insert _ hF hi]
      let g (j : J) (t : X i) := lmarginal μ s (f j) (Function.update x i t)
      have hg (j : J) (hj : j ∈ B) : Measurable (g j) :=
        ((hf j hj).lmarginal μ).comp (measurable_update x)
      have hconst (j : J) (hj : j ∈ B) (he : i ∉ E j) (t : X i) :
          g j t = lmarginal μ s (f j) x := by
        change lmarginal μ s (f j) (update x i t) = _
        have hfun : f j ∘ (Function.update · i t) = f j := funext (fun z => hdep j hj i he z t)
        rw [lmarginal_update_of_notMem (hf j hj) hi x t, hfun]
      calc
        _ ≤ ∫⁻ t, ∏ j ∈ B, (g j t)^(w j) ∂μ i := lintegral_mono fun t => ih _
        _ ≤ _ := (coordinate_holder (μ i) B (fun j => i ∈ E j) w hw (hcover i) g hg
          (fun j => lmarginal μ s (f j) x) hconst).trans_eq
            (Finset.prod_congr rfl fun j hj => by rw [lmarginal_insert _ (hf j hj) hi])
  let x₀ (i : I) : X i := Classical.choice inferInstance
  simpa [F] using hm Finset.univ x₀

/-- Lemma 6.5 on product probability spaces, with each factor integrated on
its own coordinate product as in the manuscript. -/
theorem product_finner_local {I J : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, Nonempty (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (B : Finset J) (E : J → Finset I)
    (w : J → ℝ) (hw : ∀ j ∈ B, 0 ≤ w j)
    (hcover : ∀ i, ∑ j ∈ B.filter (fun j => i ∈ E j), w j = 1)
    (f : (j : J) → (∀ i : E j, X i) → ℝ≥0∞) (hf : ∀ j ∈ B, Measurable (f j)) :
    (∫⁻ x, ∏ j ∈ B, (f j (fun i => x i.val))^(w j) ∂Measure.pi μ) ≤
      ∏ j ∈ B, (∫⁻ y, f j y ∂Measure.pi (fun i : E j => μ i.val))^(w j) := by
  classical
  let proj (j : J) (x : ∀ i, X i) (i : E j) := x i.val
  have hμ (j : J) : MeasurePreserving (proj j) (Measure.pi μ)
      (Measure.pi (fun i : E j => μ i.val)) := by
    have hsplit := measurePreserving_piEquivPiSubtypeProd μ (fun i => i ∈ E j)
    have hI : Subtype.fintype (fun i => i ∈ E j) = Finset.Subtype.fintype (E j) :=
      Subsingleton.elim _ _
    rw [hI] at hsplit
    have h := (measurePreserving_fst (μ := Measure.pi (fun i : E j => μ i.val))
      (ν := Measure.pi (fun i : {i // i ∉ E j} => μ i.val))).comp hsplit
    exact h
  have hdep (j : J) (_ : j ∈ B) (i : I) (hi : i ∉ E j) (x : ∀ l, X l) (y : X i) :
      (f j ∘ proj j) (Function.update x i y) = (f j ∘ proj j) x := by
    apply congrArg (f j)
    funext e
    apply Function.update_of_ne
    exact fun eq => hi (eq ▸ e.property)
  exact (product_finner μ B E w hw hcover (fun j => f j ∘ proj j)
    (fun j hj => (hf j hj).comp (hμ j).measurable) hdep).trans_eq
      (Finset.prod_congr rfl fun j hj => congrArg (fun z : ℝ≥0∞ => z^(w j))
        ((hμ j).lintegral_comp (hf j hj)))

end
end LottTheorems.Simplex
