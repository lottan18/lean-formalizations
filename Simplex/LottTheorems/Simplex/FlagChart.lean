import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Compactness.LocallyCompact

/-! # The positive-measure neighborhood in Appendix B.2
For the local comparison in Lemma B.3, the image of the interior of a
compact neighborhood suffices. An open quotient map supplies that image,
and full support of the finite measure makes it have positive real measure.
No choice of a unique representative is needed for the comparison.
-/
namespace LottTheorems.Simplex
open MeasureTheory Set
open scoped Topology

/-- The local chart needed to transport flags uniformly from a single lattice. -/
theorem exists_compact_flag_chart {G X : Type*} [TopologicalSpace G] [WeaklyLocallyCompactSpace G]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (π : G → X) (hπ : IsOpenMap π) (g₀ : G) :
    ∃ W : Set G, IsCompact W ∧ ∃ U : Set X, MeasurableSet U ∧ 0 < μ.real U ∧
      ∀ x ∈ U, ∃ g ∈ W, π g = x := by
  obtain ⟨W,hW,h₀⟩ := exists_compact_mem_nhds g₀
  let U := π '' interior W
  have hopen : IsOpen U := hπ _ isOpen_interior
  have hn : U.Nonempty := ⟨π g₀,mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr h₀)⟩
  refine ⟨W,hW,U,hopen.measurableSet,ENNReal.toReal_pos (hopen.measure_pos μ hn).ne' (measure_ne_top _ _),?_⟩
  rintro x ⟨g,hg,rfl⟩
  exact ⟨g,interior_subset hg,rfl⟩

end LottTheorems.Simplex
