import LottTheorems.Simplex.ResidueLift
import Mathlib.Analysis.Complex.Basic

/-! The exact finite-residue reindexing in the proof of Lemma 8.1. -/
namespace LottTheorems.Simplex

abbrev ShiftVector (d m : ℕ) := Fin d → Fin m
abbrev SmoothedRecord (d ℓ q : ℕ) := (Point d × (Fin d → ZMod q)) × ShiftVector d ℓ

/-- Change variables from a source vertex and its full shift to the translated
point, its specified residue, and the convolution index. -/
def expandedRecord (d ℓ q : ℕ) [NeZero q] :
    (Point d × ShiftVector d (ℓ*q)) ≃ SmoothedRecord d ℓ q where
  toFun := fun (z,t) =>
    let hs := (combinedShift d ℓ q).symm t
    (residueLift d q (fun j => z j + (q:ℤ)*(hs.1 j:ℤ), hs.2), hs.1)
  invFun := fun (ur,h) =>
    let ys := (residueLift d q).symm ur
    (fun j => ys.1 j - (q:ℤ)*(h j:ℤ), combinedShift d ℓ q (h,ys.2))
  left_inv := by
    rintro ⟨z,t⟩
    simp
  right_inv := by
    rintro ⟨ur,h⟩
    simp

theorem expandedRecord_point {d ℓ q : ℕ} [NeZero q] (z : Point d)
    (t : ShiftVector d (ℓ*q)) (j : Fin d) :
    (expandedRecord d ℓ q (z,t)).1.1 j = z j + (t j : ℤ) := by
  let hs := (combinedShift d ℓ q).symm t
  have h := combinedShift_val hs.1 hs.2 j
  have hshift : combinedShift d ℓ q (hs.1,hs.2) = t := (combinedShift d ℓ q).apply_symm_apply t
  rw [hshift] at h
  change z j + (q:ℤ)*(hs.1 j:ℤ) + (hs.2 j:ℤ) = _
  have h' : (t j:ℤ) = (q:ℤ)*(hs.1 j:ℤ)+(hs.2 j:ℤ) := by exact_mod_cast h
  rw [h', add_assoc]

theorem expandedRecord_residue {d ℓ q : ℕ} [NeZero q] (z : Point d)
    (t : ShiftVector d (ℓ*q)) (j : Fin d) :
    (expandedRecord d ℓ q (z,t)).1.2 j = (z j : ZMod q) := by
  change ((z j + (q:ℤ)*_ : ℤ) : ZMod q) = _
  simp

/-- On K vertices, expanding the convolutions gives exactly the averaged
shifted phase. Each side is the unnormalized sum. Its common normalization
is (q ℓ)^(-dK). Both phase factors may be arbitrary complex functions. -/
theorem record_phase_reindex {K d ℓ q : ℕ} [NeZero q]
    (modPhase : (Fin K → Fin d → ZMod q) → ℂ)
    (realPhase W : (Fin K → Point d) → ℂ) :
    (∑' u : Fin K → SmoothedRecord d ℓ q,
      modPhase (fun i => (u i).1.2) * realPhase (fun i => (u i).1.1) *
        W (fun i => ((expandedRecord d ℓ q).symm (u i)).1)) =
    ∑' p : Fin K → Point d × ShiftVector d (ℓ*q),
      modPhase (fun i j => ((p i).1 j : ZMod q)) *
        realPhase (fun i j => (p i).1 j + ((p i).2 j : ℤ)) * W (fun i => (p i).1) := by
  let e := Equiv.piCongrRight (fun _ : Fin K => expandedRecord d ℓ q)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro p
  have hu i j : (e p i).1.1 j = (p i).1 j + ((p i).2 j:ℤ) :=
    expandedRecord_point (p i).1 (p i).2 j
  have hr i j : (e p i).1.2 j = ((p i).1 j : ZMod q) :=
    expandedRecord_residue (p i).1 (p i).2 j
  have hsource i : ((expandedRecord d ℓ q).symm (e p i)).1 = (p i).1 := by
    change ((expandedRecord d ℓ q).symm (expandedRecord d ℓ q (p i))).1 = _
    rw [Equiv.symm_apply_apply]
  rw [show (fun i => (e p i).1.2) = (fun i j => ((p i).1 j : ZMod q)) from funext (fun i => funext (hr i)),
    show (fun i => (e p i).1.1) = (fun i j => (p i).1 j + ((p i).2 j : ℤ)) from funext (fun i => funext (hu i)),
    show (fun i => ((expandedRecord d ℓ q).symm (e p i)).1) = _ from funext hsource]

end LottTheorems.Simplex
