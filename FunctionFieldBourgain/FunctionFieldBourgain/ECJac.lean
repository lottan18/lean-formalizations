import FunctionFieldBourgain.ECTranslate

/-! # The Jacobian in Kuo–Liu–Zhao Lemma 4.3 -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Finset MvPolynomial
open scoped Classical
variable {I F : Type*} [Fintype I] [Field F] {w : Polynomial F}

def powerJac (w : Polynomial F) (d : I → ℕ) (x : I → Polynomial F) :=
  Matrix.of fun i j => AdjoinRoot.mk w ((d i:Polynomial F) * x j ^ (d i-1))

theorem jac_signed (d : I → ℕ) (x σ : I → Polynomial F) :
    residueJac w (signedSystem σ d) x =
      powerJac w d x * Matrix.diagonal (fun j => AdjoinRoot.mk w (σ j)) := by
  ext i j
  rw [Matrix.mul_diagonal]
  unfold residueJac powerJac signedSystem
  simp only [Matrix.of_apply,map_sum]
  rw [sum_eq_single j]
  · simp [mul_comm]
  · intro k _ hk
    simp [pderiv_X_of_ne hk]
  · simp

theorem jac_regular (hw : Irreducible w) (d : I → ℕ) (x : I → Polynomial F)
    {σ : I → ℤ} (hs : ∀ j, σ j = 1 ∨ σ j = -1) (hr : (powerJac w d x).det ≠ 0) :
    (residueJac w (signedSystem (signs F σ) d) x).det ≠ 0 := by
  let : Fact (Irreducible w) := ⟨hw⟩
  rw [jac_signed,Matrix.det_mul,Matrix.det_diagonal]
  refine mul_ne_zero hr (prod_ne_zero_iff.mpr ?_)
  intro j _
  rcases hs j with h|h <;> simp [signs,h]

end FunctionFieldBourgain.EC
