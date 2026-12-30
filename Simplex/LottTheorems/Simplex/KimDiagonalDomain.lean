import LottTheorems.Simplex.KimDiagonalHaar
import LottTheorems.Simplex.KimDiagonalInteger
import LottTheorems.Simplex.KimUnfold

/-! # A strict diagonal section

The two simultaneous reflections give a unique choice of sign.
After this choice the two integer SL actions can be reduced
independently. The real parameter t is unchanged throughout. -/
noncomputable section
open MeasureTheory Matrix SimplexDensity.UnimodularSpace
namespace LottTheorems.Simplex.Kim
variable {r s : ℕ} {D₁ : Set (RealSL r)} {D₂ : Set (RealSL s)}

def diagonalDomain (D₁ : Set (RealSL r)) (D₂ : Set (RealSL s)) : Set (DiagCoords r s) :=
  {y | y.1 = false ∧ y.2.2.1 ∈ D₁ ∧ y.2.2.2 ∈ D₂}

theorem measurable_diagonalDomain (h₁ : MeasurableSet D₁) (h₂ : MeasurableSet D₂) :
    MeasurableSet (diagonalDomain D₁ D₂) :=
  ((measurableSet_singleton false).preimage measurable_fst).inter
    ((h₁.preimage measurable_snd.snd.fst).inter (h₂.preimage measurable_snd.snd.snd))

theorem signedIntPair_move (hr : 0 < r) (hs : 0 < s) (δ : Bool)
    (a : IntegerSL r) (d : IntegerSL s) (y : DiagCoords r s) :
    (diagonalChart hr hs).symm
      (diagonalProd (castDiag (signedIntPair hr hs δ a d)) (diagonalChart hr hs y)) =
      (Bool.xor δ y.1,y.2.1,
        integerCast r a * flipFrame hr δ y.2.2.1,
        integerCast s d * flipFrame hs δ y.2.2.2) := by
  rw [castDiag_signedIntPair]
  change (diagonalChart hr hs).symm (diagonalProd
    (diagonalChart hr hs (δ,0,integerCast r a,integerCast s d)) (diagonalChart hr hs y)) = _
  rw [diagonalProd_chart,Homeomorph.symm_apply_apply]
  simp only [diagonalMove,zero_add]

theorem diagonal_transversal (hr : 0 < r) (hs : 0 < s)
    (hD₁ : KimDomain D₁) (hD₂ : KimDomain D₂) (x : Diag r s) :
    ∃! u : IntDiag r s, (diagonalChart hr hs).symm (diagonalProd (castDiag u) x) ∈
      diagonalDomain D₁ D₂ := by
  obtain ⟨y,rfl⟩ := (diagonalChart hr hs).surjective x
  obtain ⟨a,ha,ha'⟩ := hD₁ (flipFrame hr y.1 y.2.2.1)
  obtain ⟨d,hd,hd'⟩ := hD₂ (flipFrame hs y.1 y.2.2.2)
  refine ⟨signedIntPair hr hs y.1 a d,?_,?_⟩
  · simp only [signedIntPair_move]
    have hh : Bool.xor y.1 y.1 = false := by cases y.1 <;> rfl
    exact ⟨hh,ha,hd⟩
  · intro u hu
    obtain ⟨δ,b,c,rfl⟩ := signedIntPair_exists hr hs u
    rw [signedIntPair_move] at hu
    change Bool.xor δ y.1 = false ∧ integerCast r b * flipFrame hr δ y.2.2.1 ∈ D₁ ∧
      integerCast s c * flipFrame hs δ y.2.2.2 ∈ D₂ at hu
    have he (i j : Bool) : Bool.xor i j = false → i = j := by
      cases i <;> cases j <;> decide
    have h : δ = y.1 := he _ _ hu.1
    subst δ
    rw [ha' b hu.2.1,hd' c hu.2.2]

theorem diagonal_time_invariant (hr : 0 < r) (hs : 0 < s)
    (u : IntDiag r s) (x : Diag r s) :
    ((diagonalChart hr hs).symm (diagonalProd (castDiag u) x)).2.1 =
      ((diagonalChart hr hs).symm x).2.1 := by
  obtain ⟨δ,a,d,rfl⟩ := signedIntPair_exists hr hs u
  obtain ⟨y,rfl⟩ := (diagonalChart hr hs).surjective x
  rw [signedIntPair_move,Homeomorph.symm_apply_apply]

end LottTheorems.Simplex.Kim
