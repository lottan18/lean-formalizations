import LottTheorems.Simplex.KimDiagonalChart
import LottTheorems.Simplex.KimDiagonalReflection

/-! # Left invariance in the diagonal coordinates

Left multiplication permutes the signs, translates the logarithmic
coordinate, and acts by a reflection automorphism followed by a left
translation on each special linear factor. All four operations preserve
the corresponding measures. -/

noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure SimplexDensity.UnimodularSpace
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

instance diagonalMeasure_finite_compacts (r s : ℕ) :
    IsFiniteMeasureOnCompacts (diagonalMeasure r s) := by
  unfold diagonalMeasure
  infer_instance

instance diagonalMeasure_open_pos (r s : ℕ) : IsOpenPosMeasure (diagonalMeasure r s) := by
  let : IsOpenPosMeasure (count : Measure Bool) := ⟨fun _ _ h => count_ne_zero_iff.mpr h⟩
  unfold diagonalMeasure
  infer_instance

theorem signedFrame_mul (hr : 0 < r) (δ ε : Bool) (t u : ℝ) (a b : RealSL r) :
    signedFrame δ t a * signedFrame ε u b =
      signedFrame (Bool.xor δ ε) (t+u) (a * flipFrame hr δ b) := by
  simp only [signedFrame,signedPart,Matrix.smul_mul,Matrix.mul_smul,smul_smul,add_div,Real.exp_add]
  rw [mul_comm (Real.exp (u/r)) (Real.exp (t/r))]
  congr 1
  change (a.val * S r δ) * (b.val * S r ε) =
    a.val * (S r δ * b.val * S r δ) * S r (Bool.xor δ ε)
  rw [← S_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (S r δ) (S r δ),S_mul_self,Matrix.one_mul]

def diagonalMove (hr : 0 < r) (hs : 0 < s) (x y : DiagCoords r s) : DiagCoords r s :=
  (Bool.xor x.1 y.1,x.2.1 + y.2.1,
    x.2.2.1 * flipFrame hr x.1 y.2.2.1, x.2.2.2 * flipFrame hs x.1 y.2.2.2)

theorem diagonalProd_chart (hr : 0 < r) (hs : 0 < s) (x y : DiagCoords r s) :
    diagonalProd (diagonalChart hr hs x) (diagonalChart hr hs y) =
      diagonalChart hr hs (diagonalMove hr hs x y) := by
  apply Subtype.ext
  apply Prod.ext
  · change signedFrame x.1 (-x.2.1) x.2.2.1 * signedFrame y.1 (-y.2.1) y.2.2.1 =
      signedFrame (Bool.xor x.1 y.1) (-(x.2.1 + y.2.1))
        (x.2.2.1 * flipFrame hr x.1 y.2.2.1)
    rw [neg_add,signedFrame_mul hr]
  · exact signedFrame_mul hs _ _ _ _ _ _

theorem signMove_preserving (δ : Bool) : MeasurePreserving (Bool.xor δ) count count := by
  have h : Function.Involutive (Bool.xor δ) := by intro ε; cases δ <;> cases ε <;> rfl
  have hm : Measurable (Bool.xor δ) := continuous_of_discreteTopology.measurable
  refine ⟨hm,?_⟩
  ext T hT
  have ht : T ⊆ Set.range (Bool.xor δ) := fun y _ => h.surjective y
  rw [Measure.map_apply hm hT,count_apply (hT.preimage hm),count_apply hT,
    ← h.injective.encard_image,Set.image_preimage_eq_of_subset ht]

theorem diagonalMove_preserving (hr : 0 < r) (hs : 0 < s) (x : DiagCoords r s) :
    MeasurePreserving (diagonalMove hr hs x) (diagonalMeasure r s) (diagonalMeasure r s) := by
  have ha := (measurePreserving_mul_left (haarMeasure r) x.2.2.1).comp
    (flipFrame_preserving hr x.1)
  have hd := (measurePreserving_mul_left (haarMeasure s) x.2.2.2).comp
    (flipFrame_preserving hs x.1)
  exact (signMove_preserving x.1).prod
    ((measurePreserving_add_left volume x.2.1).prod (ha.prod hd))

theorem diagonal_preserving (hr : 0 < r) (hs : 0 < s) (x : Diag r s) :
    MeasurePreserving
      (fun y => (diagonalChart hr hs).symm (diagonalProd x (diagonalChart hr hs y)))
      (diagonalMeasure r s) (diagonalMeasure r s) := by
  obtain ⟨z,rfl⟩ := (diagonalChart hr hs).surjective x
  simp only [diagonalProd_chart,Homeomorph.symm_apply_apply]
  exact diagonalMove_preserving hr hs z

theorem diagonal_lintegral_left (hr : 0 < r) (hs : 0 < s) (x : Diag r s)
    {f : Diag r s → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f (diagonalProd x (diagonalChart hr hs y)) ∂diagonalMeasure r s) =
      ∫⁻ y, f (diagonalChart hr hs y) ∂diagonalMeasure r s := by
  have h := (diagonal_preserving hr hs x).lintegral_comp
    (f:=fun y => f (diagonalChart hr hs y)) (hf.comp (diagonalChart hr hs).continuous.measurable)
  simpa only [Homeomorph.apply_symm_apply] using h

end LottTheorems.Simplex.Kim
