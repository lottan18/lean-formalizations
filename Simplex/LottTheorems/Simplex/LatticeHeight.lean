import LottTheorems.Simplex.FlagVolume
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # The determinant of a primitive lattice in its real span
Appendix B uses the Euclidean volume of any integral basis as the height.
Independence of the basis follows from the sign of an integral
change-of-basis determinant.
-/
namespace LottTheorems.Simplex
noncomputable section
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def integerWedge (r : ℕ) (A : Submodule ℤ E) :=
  (show E [⋀^Fin r]→ₗ[ℤ] (⋀[ℝ]^r E) from
    ⟨(exteriorPower.ιMulti ℝ r).toMultilinearMap.restrictScalars ℤ,
      fun v i j hij hn => (exteriorPower.ιMulti ℝ r).map_eq_zero_of_eq v hij hn⟩).compLinearMap A.subtype

/-- An integral change of basis contributes a unit determinant, hence its
absolute exterior volume stays fixed. -/
theorem gramVolume_basis_independent {r : ℕ} (A : Submodule ℤ E) (b b' : Basis (Fin r) ℤ A) :
    gramVolume (fun i => (b i : E)) = gramVolume (fun i => (b' i : E)) := by
  let f := integerWedge r A
  have hmap : f = b.det.smulRight (f b) := by
    refine b.ext_alternating fun i hi => ?_
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change f (b ∘ σ) = (b.det.smulRight (f b)) (b ∘ σ)
    simp [AlternatingMap.map_perm,AlternatingMap.smulRight,Basis.det_self]
  have he : f b' = b.det b' • f b := congrArg (fun h => h b') hmap
  rw [← norm_wedge_eq_gramVolume, ← norm_wedge_eq_gramVolume]
  change ‖f b‖ = ‖f b'‖
  rw [he]
  rcases Int.isUnit_iff.mp (b.isUnit_det b') with h | h <;> simp [h]

/-- Rank-r height, with zero for a module admitting no rank-r integral basis. -/
def latticeHeight (r : ℕ) (A : Submodule ℤ E) : ℝ := by
  classical
  exact if hb : Nonempty (Basis (Fin r) ℤ A) then
    gramVolume (fun i => ((Classical.choice hb) i : E)) else 0

theorem latticeHeight_eq_basis {r : ℕ} (A : Submodule ℤ E) (b : Basis (Fin r) ℤ A) :
    latticeHeight r A = gramVolume (fun i => (b i : E)) := by
  classical
  rw [latticeHeight, dif_pos ⟨b⟩]
  exact gramVolume_basis_independent A _ _

/-- Submodules of a finite-rank integral lattice have an integral basis
at exactly their module rank. -/
theorem latticeBasis_of_rank {n r : ℕ} {L A : Submodule ℤ E} (hA : A ≤ L)
    (b : Basis (Fin n) ℤ L) (hr : Module.finrank ℤ A = r) :
    Nonempty (Basis (Fin r) ℤ A) := by
  obtain ⟨m,b'⟩ := Submodule.basisOfPidOfLE hA b
  have he : Module.finrank ℤ A = m := by simpa using Module.finrank_eq_card_basis b'
  have hm : m = r := he.symm.trans hr
  exact ⟨b'.reindex (finCongr hm)⟩

/-- The compact determinant distortion in B.3 for actual integral submodules. -/
theorem compact_latticeHeight_distortion (r : ℕ) {W : Set (E →L[ℝ] E)} (hW : IsCompact W) :
    ∃ C > (0:ℝ), ∀ g ∈ W, Function.Injective g → ∀ A : Submodule ℤ E,
      Nonempty (Basis (Fin r) ℤ A) →
      latticeHeight r (A.map (g.toLinearMap.restrictScalars ℤ)) ≤ C*latticeHeight r A := by
  obtain ⟨C,hC,hd⟩ := compact_gramVolume_distortion r hW
  refine ⟨C,hC,?_⟩
  intro g hg hi A hb
  obtain ⟨b⟩ := hb
  let e := Submodule.equivMapOfInjective (g.toLinearMap.restrictScalars ℤ) hi A
  rw [latticeHeight_eq_basis A b, latticeHeight_eq_basis _ (b.map e)]
  exact hd g hg (fun i => (b i : E))

end
end LottTheorems.Simplex
