import LottTheorems.Simplex.KimCellFubini
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.LIntegral

/-! # The unipotent factor in left Haar measure

In coordinates diag(A,D) n(U), left multiplication by
diag(B,C) n(V) sends the diagonal part to (BA, CD) and translates
the unipotent coordinate by A⁻¹ V D. Translation invariance on
each fiber therefore gives the product measure in these coordinates.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Matrix
open scoped ENNReal
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

instance blockVolume_addHaar (r s : ℕ) : (blockVolume r s).IsAddHaarMeasure := by
  let e : (Fin s × Fin r → ℝ) ≃+ Block r s :=
    { (matrixCoords r s).toEquiv with map_add' := fun _ _ => rfl }
  have he : Continuous e := continuous_matrix fun i j => continuous_apply (j,i)
  have hi : Continuous e.symm := continuous_pi fun ji : Fin s × Fin r =>
    (continuous_id (X:=Block r s)).matrix_elem ji.2 ji.1
  exact e.isAddHaarMeasure_map volume he hi

theorem unipotent_shear_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {g : X → Y} (hg : MeasurePreserving g μ ν)
    {v : X → Block r s} (hv : Measurable v) :
    MeasurePreserving (fun z : X × Block r s => (g z.1, z.2 + v z.1))
      (μ.prod (blockVolume r s)) (ν.prod (blockVolume r s)) := by
  let T := fun z : X × Block r s => (g z.1,z.2 + v z.1)
  have hT : Measurable T := (hg.measurable.comp measurable_fst).prodMk
    (measurable_snd.add (hv.comp measurable_fst))
  refine ⟨hT,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  have h : Measurable fun z => f (T z) := hf.comp hT
  rw [lintegral_map hf hT,lintegral_prod _ h.aemeasurable,lintegral_prod _ hf.aemeasurable]
  apply Eq.trans _ (hg.lintegral_comp (f:=fun y => ∫⁻ U, f (y,U) ∂blockVolume r s)
    hf.lintegral_prod_right')
  apply lintegral_congr
  intro x
  exact lintegral_add_right_eq_self (fun U => f (g x,U)) (v x)

theorem unipotent_left_preserving {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul H]
    (ν : Measure H) [ν.IsMulLeftInvariant] {A : H → Block r r} {D : H → Block s s}
    (hA : Measurable A) (hD : Measurable D) (g : H) (V : Block r s) :
    MeasurePreserving (fun z : H × Block r s => (g*z.1,z.2 + (A z.1)⁻¹ * V * D z.1))
      (ν.prod (blockVolume r s)) (ν.prod (blockVolume r s)) :=
  unipotent_shear_preserving (measurePreserving_mul_left ν g)
    (measurable_block_mul (measurable_block_mul (measurable_block_inv hA) measurable_const) hD)

end LottTheorems.Simplex.Kim
