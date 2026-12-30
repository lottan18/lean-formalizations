import LottTheorems.Simplex.ArcNorm
import LottTheorems.Simplex.CutPower

/-! Positive integer boxes and the coordinate order used by the tensor power. -/
namespace LottTheorems.Simplex
open Finset
noncomputable section

/-- Coordinatewise enumeration of the points of the actual box [N]^d. -/
def minorBoxEquiv (N d : ℕ) : (Fin d → Fin N) ≃ ↥(box d N) where
  toFun x := ⟨fun k => ((x k).val:ℤ)+1, mem_box.mpr fun k => by
    have := (x k).isLt
    omega⟩
  invFun z k := ⟨(z.val k - 1).toNat, by have := mem_box.mp z.property k; omega⟩
  left_inv x := by funext i; apply Fin.ext; dsimp; omega
  right_inv z := by
    apply Subtype.ext
    funext i
    have := mem_box.mp z.property i
    dsimp
    omega

/-- Group the coordinates by dimension first and then by the vertex of the cut. -/
def minorTensorChart {s : ℕ} {I : Type*} (N d : ℕ) (e : Fin s ≃ I) :
    (Fin d → Fin s → Fin N) ≃ (I → ↥(box d N)) where
  toFun x i := minorBoxEquiv N d (fun k => x k (e.symm i))
  invFun z k i := (minorBoxEquiv N d).symm (z (e i)) k
  left_inv x := by funext k i; simp
  right_inv z := by funext i; simp

theorem minorTensorChart_entry {s : ℕ} {I : Type*} (N d : ℕ) (e : Fin s ≃ I)
    (x : Fin d → Fin s → Fin N) (i : Fin s) (k : Fin d) :
    (minorTensorChart N d e x (e i)).val k = ((x k i).val:ℤ)+1 := by
  change ((x k (e.symm (e i))).val:ℤ)+1 = _
  rw [e.symm_apply_apply]

/-- The ℓ² norm on the box subtype in the cut reduction is the unnormalized
square root of the sum over the original integer box. -/
theorem minor_box_l2 {d : ℕ} (N : ℕ) (f : Point d → ℝ) :
    cutL2 (fun z : ↥(box d N) => (f z.val:ℂ)) =
      Real.sqrt (∑ x ∈ box d N, f x ^ 2) := by
  apply (sq_eq_sq₀ (cutL2_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [cutL2_sq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), ← Finset.sum_coe_sort (box d N) (fun x => f x^2)]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

end
end LottTheorems.Simplex
