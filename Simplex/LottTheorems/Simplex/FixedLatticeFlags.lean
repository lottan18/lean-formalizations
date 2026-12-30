import LottTheorems.Simplex.LatticeHeight
import LottTheorems.Simplex.PrimitiveFlags

/-! # The two-height count for a fixed lattice
Appendix B, Lemma B.3 of arXiv:2609.13126v4. The flags are actual
saturated integral submodules with the Euclidean determinant height.
The input is Kim's two-height integral and a compact local coordinate
chart on a neighborhood of positive measure in the lattice space.
-/
namespace LottTheorems.Simplex
open MeasureTheory Module
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def changeAmbient {A B : Submodule ℤ E} {p q : ℕ} (h : A = B) :
    PrimitiveLatticeFlag A p q ≃ PrimitiveLatticeFlag B p q :=
  Equiv.cast (congrArg (fun S => PrimitiveLatticeFlag S p q) h)

private theorem changeAmbient_val {A B : Submodule ℤ E} {p q : ℕ} (h : A = B)
    (z : PrimitiveLatticeFlag A p q) : (changeAmbient h z).val = z.val := by
  subst B
  rfl

theorem fixedLatticeFlags_of_kim {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (L : X → Submodule ℤ E) (Z : X) (U : Set X)
    (hU : MeasurableSet U) (hμ : 0 < μ.real U) {n p q : ℕ}
    (b : Basis (Fin n) ℤ (L Z)) {W : Set (E →L[ℝ] E)} (hW : IsCompact W)
    (hchart : ∀ x ∈ U, ∃ g ∈ W, Function.Injective g ∧
      (L Z).map (g.toLinearMap.restrictScalars ℤ) = L x)
    (family : ∀ x, ℝ → ℝ → Finset (PrimitiveLatticeFlag (L x) p q))
    (hfamily : ∀ x u v f, f ∈ family x u v ↔ latticeHeight p f.val.1 ≤ u ∧ latticeHeight q f.val.2 ≤ v)
    {a : ℝ} (ha : 0 < a) (hKim : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      Integrable (fun x => ((family x u v).card : ℝ)) μ ∧
      (∫ x, ((family x u v).card : ℝ) ∂μ) = a*u^q*v^(n-p)) :
    ∃ C > (0:ℝ), ∀ u v : ℝ, 1 ≤ u → 1 ≤ v →
      ((family Z u v).card : ℝ) ≤ C*u^q*v^(n-p) := by
  obtain ⟨c₁,h₁,D₁⟩ := compact_latticeHeight_distortion p hW
  obtain ⟨c₂,h₂,D₂⟩ := compact_latticeHeight_distortion q hW
  refine ⟨a*c₁^q*c₂^(n-p)/μ.real U, by positivity, ?_⟩
  intro u v hu hv
  apply twoHeightFlagCount_of_mean μ _ family Z U hU hμ q (n-p) h₁ h₂ hKim _ hu hv
  intro u v _ _ x hx
  obtain ⟨g,hg,hi,hL⟩ := hchart x hx
  let G := g.toLinearMap.restrictScalars ℤ
  let T := (transportPrimitiveFlag (L Z) p q G hi).trans (changeAmbient hL).toEmbedding
  have hm (z : ↑(family Z u v)) : T z.val ∈ family x (c₁*u) (c₂*v) := by
    obtain ⟨hz₁,hz₂⟩ := (hfamily Z u v z.val).mp z.property
    apply (hfamily x _ _ _).mpr
    have he : (T z.val).val = (z.val.val.1.map G, z.val.val.2.map G) :=
      changeAmbient_val hL _
    rw [he]
    constructor
    · exact (D₁ g hg hi _ (latticeBasis_of_rank z.val.property.1.1 b z.val.property.2.2.2.1)).trans
        (mul_le_mul_of_nonneg_left hz₁ h₁.le)
    · exact (D₂ g hg hi _ (latticeBasis_of_rank z.val.property.2.1.1 b z.val.property.2.2.2.2)).trans
        (mul_le_mul_of_nonneg_left hz₂ h₂.le)
  exact ⟨⟨fun z => ⟨T z.val, hm z⟩, fun z z' h =>
    Subtype.ext (T.injective (congrArg (fun z : ↑(family x (c₁*u) (c₂*v)) => z.val) h))⟩⟩

end
end LottTheorems.Simplex
