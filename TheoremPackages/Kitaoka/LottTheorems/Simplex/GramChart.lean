import LottTheorems.Simplex.KitaokaLocal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A finite-field chart for Gram equations.
The projections onto s totally isotropic directions have full row rank outside
a proportion at most p^(k-s). On this chart we can prescribe the Gram matrix
by translations preserving the projection. -/
namespace LottTheorems.Simplex.GramChart
noncomputable section
open Matrix Finset
open scoped Classical
variable {s d k p : ℕ} {F : Type} [Field F]

structure Frame (s d : ℕ) (F : Type) [Field F] where
  U : Fin s → Fin d → F
  W : Fin s → Fin d → F
  iso : ∀ a b, U a ⬝ᵥ U b = 0
  dual : ∀ a b, W a ⬝ᵥ U b = if a = b then 1 else 0

theorem frame_exists (p : ℕ) [Fact p.Prime] (hd : 4*s ≤ d) : Nonempty (Frame s d (ZMod p)) := by
  obtain ⟨a,b,h⟩ := ZMod.sq_add_sq p (-1)
  let e : Fin s × Fin 4 ↪ Fin d :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by omega))
  let v (i : Fin s) (j : Fin 4) (x : ZMod p) : Fin d → ZMod p := Pi.single (e (i,j)) x
  let U (i : Fin s) := v i 0 1 + v i 1 a + v i 2 b
  have dot (i j : Fin s) (r t : Fin 4) (x y : ZMod p) :
      v i r x ⬝ᵥ v j t y = if i = j ∧ r = t then x*y else 0 := by
    simp [v, Pi.single_apply, eq_comm]
  refine ⟨⟨U, fun i => v i 0 1, ?_, ?_⟩⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      simp [U,add_dotProduct,dotProduct_add,dot]
      <;> linear_combination h
    · simp [U,add_dotProduct,dotProduct_add,dot,hij]
  · intro i j
    simp [U,dotProduct_add,dot]

abbrev Rows (k d : ℕ) (F : Type) := Fin k → Fin d → F

namespace Frame
variable (E : Frame s d F)

def proj (X : Rows k d F) : Matrix (Fin k) (Fin s) F := fun i a => X i ⬝ᵥ E.U a

def Good (X : Rows k d F) : Prop := (E.proj X).vecMulLinear.ker = ⊥

def expand (u : Fin s → F) : Fin d → F := ∑ a, u a • E.U a

theorem expand_iso (u : Fin s → F) (a : Fin s) : E.expand u ⬝ᵥ E.U a = 0 := by
  simp [expand, sum_dotProduct, smul_dotProduct, E.iso]

theorem expand_pair (u v : Fin s → F) : E.expand u ⬝ᵥ E.expand v = 0 := by
  change E.expand u ⬝ᵥ (∑ a, v a • E.U a) = 0
  simp [dotProduct_sum, dotProduct_smul, E.expand_iso]

def coords (A : Matrix (Fin k) (Fin s) F) (y : Fin k → F) (a : Fin s) : F :=
  y ⬝ᵥ A.vecMulLinear.leftInverse (Pi.single a 1)

theorem expand_dot (X : Rows k d F) (hX : E.Good X) (y : Fin k → F) (j : Fin k) :
    E.expand (coords (E.proj X) y) ⬝ᵥ X j = y j := by
  let A := E.proj X
  have hs : ∑ a, A j a • (Pi.single a (1:F)) = A.row j := by
    ext b
    simp [Pi.single_apply,Finset.sum_apply]
  have hl : A.vecMulLinear.leftInverse (A.row j) = Pi.single j 1 := by
    simpa only [Matrix.vecMulLinear_apply, Matrix.single_one_vecMul] using
      LinearMap.leftInverse_apply_of_inj (f := A.vecMulLinear) hX (Pi.single j 1)
  calc
    _ = y ⬝ᵥ A.vecMulLinear.leftInverse (∑ a, A j a • (Pi.single a (1:F))) := by
      simp only [expand,sum_dotProduct,smul_dotProduct,coords,map_sum,map_smul,dotProduct_sum,
        dotProduct_smul,smul_eq_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [dotProduct_comm (E.U a),mul_comm]
      rfl
    _ = y j := by rw [hs, hl, dotProduct_single, mul_one]

def shift (X : Rows k d F) (B : Rows k k F) : Rows k d F :=
  fun i => X i + E.expand (coords (E.proj X) (B i))

@[simp] theorem proj_shift (X : Rows k d F) (B : Rows k k F) :
    E.proj (E.shift X B) = E.proj X := by
  ext i a
  simp [proj,shift,add_dotProduct,E.expand_iso]

theorem shift_dot (X : Rows k d F) (hX : E.Good X) (B : Rows k k F) (i j : Fin k) :
    E.shift X B i ⬝ᵥ E.shift X B j = X i ⬝ᵥ X j + B i j + B j i := by
  simp only [shift,add_dotProduct,dotProduct_add,E.expand_pair,E.expand_dot X hX]
  rw [dotProduct_comm (X i) (E.expand _), E.expand_dot X hX]
  ring

theorem shift_good (X : Rows k d F) (hX : E.Good X) (B : Rows k k F) :
    E.Good (E.shift X B) := by simpa only [Good,proj_shift] using hX

theorem shift_injective (B : Rows k k F) : Function.Injective (fun X => E.shift X B) := by
  intro X Y h
  have hp : E.proj X = E.proj Y := by simpa only [proj_shift] using congrArg E.proj h
  funext i
  have hi := congrFun h i
  simp only [shift,hp,add_left_inj] at hi
  exact hi

theorem has_dual (X : Rows k d F) (hX : E.Good X) :
    ∃ V : Rows k d F, ∀ i j, V i ⬝ᵥ X j = if i = j then 1 else 0 := by
  refine ⟨fun i => E.expand (coords (E.proj X) (Pi.single i 1)),fun i j => ?_⟩
  simp [E.expand_dot X hX,Pi.single_apply,eq_comm]

end Frame
end
end LottTheorems.Simplex.GramChart
