import LottTheorems.Simplex.FixedLatticeFlags
import LottTheorems.Simplex.FlagChart

/-! # Lemma B.3 from Kim's two-height formula
The parameter space in Kim's result is the quotient of the real special
linear group parametrizing unimodular lattices. In any open quotient
model satisfying the stated mean formula, the fixed lattice estimate
follows. Compact chart selection, determinant distortion, primitivity,
both rank conditions and the measure inequality are supplied here.
-/
namespace LottTheorems.Simplex
open MeasureTheory Module Set
noncomputable section

theorem twoHeight_fixedLattice_of_kim {G X E : Type*}
    [TopologicalSpace G] [WeaklyLocallyCompactSpace G]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (L : X → Submodule ℤ E) (Z : X) {n p q : ℕ} (b : Basis (Fin n) ℤ (L Z))
    (π : G → X) (hπ : IsOpenMap π) (g₀ : G) (action : G → E →L[ℝ] E)
    (hcont : Continuous action) (hinj : ∀ g, Function.Injective (action g))
    (horbit : ∀ g, (L Z).map ((action g).toLinearMap.restrictScalars ℤ) = L (π g))
    (family : ∀ x, ℝ → ℝ → Finset (PrimitiveLatticeFlag (L x) p q))
    (hfamily : ∀ x u v f, f ∈ family x u v ↔ latticeHeight p f.val.1 ≤ u ∧ latticeHeight q f.val.2 ≤ v)
    {a : ℝ} (ha : 0 < a) (hKim : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      Integrable (fun x => ((family x u v).card : ℝ)) μ ∧
      (∫ x, ((family x u v).card : ℝ) ∂μ) = a*u^q*v^(n-p)) :
    ∃ C > (0:ℝ), ∀ u v : ℝ, 1 ≤ u → 1 ≤ v →
      ((family Z u v).card : ℝ) ≤ C*u^q*v^(n-p) := by
  obtain ⟨W,hW,U,hU,hμ,hcover⟩ := exists_compact_flag_chart μ π hπ g₀
  refine fixedLatticeFlags_of_kim μ L Z U hU hμ b (hW.image hcont) ?_ family hfamily ha hKim
  intro x hx
  obtain ⟨g,hg,rfl⟩ := hcover x hx
  exact ⟨action g,mem_image_of_mem _ hg,hinj g,horbit g⟩

end
end LottTheorems.Simplex
