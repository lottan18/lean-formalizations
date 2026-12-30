import LottTheorems.Simplex.KimShear
import LottTheorems.Simplex.KimCellHaar

/-! The parabolic in diagonal and unipotent coordinates. -/
open Matrix SimplexDensity.UnimodularSpace SimplexDensity.LatticeGeometry
noncomputable section
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ}

abbrev BlockPair (r s : ℕ) := {z : Sq r ℝ × Sq s ℝ // z.1.det * z.2.det = 1}

def pairOf (p : P r s) : BlockPair r s := ⟨(tl p,br p),block_det p⟩
def assemble (z : BlockPair r s × Block r s) : P r s :=
  block z.1.val.1 (z.1.val.1 * z.2) z.1.val.2 z.1.property

@[simp] theorem pairOf_assemble (z : BlockPair r s × Block r s) :
    pairOf (assemble z) = z.1 := by
  apply Subtype.ext
  simp [pairOf,assemble]

@[simp] theorem shear_assemble (z : BlockPair r s × Block r s) :
    shear (assemble z) = z.2 := by
  have hu := tl_unit (assemble z)
  simp only [assemble,tl_block] at hu
  rw [shear,assemble,tl_block,tr_block,← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]

@[simp] theorem assemble_pair (p : P r s) : assemble (pairOf p,shear p) = p := by
  apply block_ext <;> simp [assemble,pairOf,tl_shear]

theorem continuous_assemble : Continuous (assemble (r:=r) (s:=s)) := by
  let X := BlockPair r s × Block r s
  have ha : Continuous (fun z : X => z.1.val.1) := continuous_fst.subtype_val.fst
  have hb : Continuous (fun z : X => z.1.val.1 * z.2) := ha.matrix_mul continuous_snd
  have hd : Continuous (fun z : X => z.1.val.2) := continuous_fst.subtype_val.snd
  have hc : Continuous (fun _ : X => (0:Block s r)) := continuous_const
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  exact (ha.matrix_fromBlocks hb hc hd).matrix_reindex finSumFinEquiv finSumFinEquiv

theorem continuous_tl : Continuous (tl (r:=r) (s:=s)) := by
  have h : Continuous (fun p : P r s => p.val.val) := by fun_prop
  exact h.matrix_submatrix (Fin.castAdd s) (Fin.castAdd s)

theorem continuous_tr : Continuous (tr (r:=r) (s:=s)) := by
  have h : Continuous (fun p : P r s => p.val.val) := by fun_prop
  exact h.matrix_submatrix (Fin.castAdd s) (Fin.natAdd r)

theorem continuous_br : Continuous (br (r:=r) (s:=s)) := by
  have h : Continuous (fun p : P r s => p.val.val) := by fun_prop
  exact h.matrix_submatrix (Fin.natAdd r) (Fin.natAdd r)

theorem continuous_shear : Continuous (shear (r:=r) (s:=s)) := by
  have hi : Continuous (fun p : P r s => (tl p)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (continuousAt_matrix_inv _ (by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun a => Ring.inverse_eq_inv a]
      exact continuousAt_inv₀ (tl_unit p).ne_zero)).comp continuous_tl.continuousAt
  exact hi.matrix_mul continuous_tr

def blockChart (r s : ℕ) : BlockPair r s × Block r s ≃ₜ P r s where
  toFun := assemble
  invFun := fun p => (pairOf p,shear p)
  left_inv := fun z => Prod.ext (pairOf_assemble z) (shear_assemble z)
  right_inv := assemble_pair
  continuous_toFun := continuous_assemble
  continuous_invFun :=
    ((continuous_tl.prodMk continuous_br).subtype_mk block_det).prodMk continuous_shear

end LottTheorems.Simplex.Kim
end
