import LottTheorems.Simplex.Geometry
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The representative and counting identities used in §8.1. -/
namespace LottTheorems.Simplex

open scoped ENNReal

/-- Given the residue and the translated point, recover the unique lattice
representative by taking the least nonnegative residue of their difference. -/
def residueLift (d q : ℕ) [NeZero q] :
    (Point d × (Fin d → Fin q)) ≃ (Point d × (Fin d → ZMod q)) where
  toFun := fun (y,s) => (fun j => y j + (s j : ℤ), fun j => (y j : ZMod q))
  invFun := fun (u,r) =>
    (fun j => u j - (((u j : ZMod q) - r j).val : ℤ),
     fun j => ⟨((u j : ZMod q) - r j).val, ZMod.val_lt _⟩)
  left_inv := by
    rintro ⟨y,s⟩
    have h j : ((((y j + (s j : ℤ) : ℤ) : ZMod q) - (y j : ZMod q)).val) = (s j).val := by
      push_cast
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (s j).isLt]
    apply Prod.ext
    · funext j
      exact (by change y j + (s j : ℤ) - _ = y j; rw [h]; omega)
    · funext j
      exact Fin.ext (h j)
  right_inv := by
    rintro ⟨u,r⟩
    apply Prod.ext
    · funext j
      exact sub_add_cancel _ _
    · funext j
      change ((u j - (((u j : ZMod q) - r j).val : ℤ) : ℤ) : ZMod q) = r j
      push_cast
      rw [ZMod.natCast_zmod_val, sub_sub_cancel]

/-- Equation (8.2) before division by the residue-space cardinality, valid for
all nonnegative weights, including the squared norm of the convolution. -/
theorem residueLift_tsum {d q : ℕ} [NeZero q] (W : Point d → ℝ≥0∞) :
    (∑' ur : Point d × (Fin d → ZMod q), W (((residueLift d q).symm ur).1)) =
      (q : ℝ≥0∞)^d * ∑' y, W y := by
  calc
    _ = ∑' p : Point d × (Fin d → Fin q), W p.1 :=
      (residueLift d q).symm.tsum_eq (fun p => W p.1)
    _ = ∑' y : Point d, ∑' _s : Fin d → Fin q, W y := ENNReal.tsum_prod (f := fun y (_ : Fin d → Fin q) => W y)
    _ = ∑' y : Point d, (q : ℝ≥0∞)^d * W y := by
      apply tsum_congr
      intro y
      simp [tsum_fintype, nsmul_eq_mul]
    _ = _ := ENNReal.tsum_mul_left

/-- The normalized counting measure on residues exactly cancels the choices of shift. -/
theorem residueLift_average {d q : ℕ} [NeZero q] (W : Point d → ℝ≥0∞) :
    ((q : ℝ≥0∞)^d)⁻¹ * (∑' ur : Point d × (Fin d → ZMod q),
        W (((residueLift d q).symm ur).1)) = ∑' y, W y := by
  have hq : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [residueLift_tsum, ← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ hq) (by finiteness), one_mul]

/-- In each coordinate the combined shift is q h + s. -/
def combinedShift (d ℓ q : ℕ) :
    ((Fin d → Fin ℓ) × (Fin d → Fin q)) ≃ (Fin d → Fin (ℓ*q)) where
  toFun := fun (h,s) j => finProdFinEquiv (h j, s j)
  invFun := fun t => (fun j => (finProdFinEquiv.symm (t j)).1, fun j => (finProdFinEquiv.symm (t j)).2)
  left_inv := by
    rintro ⟨h,s⟩
    simp
  right_inv := by
    intro t
    funext j
    exact finProdFinEquiv.apply_symm_apply (t j)

theorem combinedShift_val {d ℓ q : ℕ} (h : Fin d → Fin ℓ) (s : Fin d → Fin q) (j : Fin d) :
    ((combinedShift d ℓ q (h,s) j).val) = q*(h j).val + (s j).val := by
  change (s j).val + q*(h j).val = _
  exact Nat.add_comm _ _

theorem translated_record_mem_box {d N ℓ q : ℕ} {z : Point d} (hz : z ∈ box d N)
    (h : Fin d → Fin ℓ) (s : Fin d → Fin q) :
    (fun j => z j + (q : ℤ)*(h j : ℤ) + (s j : ℤ)) ∈ box d (N+q*ℓ) := by
  rw [mem_box] at hz ⊢
  intro j
  have hbound : q*(h j).val + (s j).val < ℓ*q := by
    rw [← combinedShift_val h s j]
    exact (combinedShift d ℓ q (h,s) j).isLt
  have hh : (q : ℤ)*(h j : ℤ) + (s j : ℤ) < (ℓ : ℤ)*q := by exact_mod_cast hbound
  have hnon : 0 ≤ (q : ℤ)*(h j : ℤ) + (s j : ℤ) := by positivity
  push_cast
  rw [mul_comm (q : ℤ) (ℓ : ℤ)]
  constructor <;> linarith [(hz j).1,(hz j).2]

end LottTheorems.Simplex
