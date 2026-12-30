import LottTheorems.Simplex.KimDiagonal

/-! # The integer diagonal pairs

Both integer determinants are 1, or both are −1. Factoring off
the two reflections on the right leaves a pair in the integer
special linear groups. -/
noncomputable section
open Matrix SimplexDensity.UnimodularSpace
namespace LottTheorems.Simplex.Kim
variable {r s t : ℕ}

abbrev IntDiag (r s : ℕ) := {z : Sq r ℤ × Sq s ℤ // z.1.det * z.2.det = 1}

theorem castBlock_mul (A : IntBlock r s) (D : IntBlock s t) :
    castBlock (A * D) = castBlock A * castBlock D :=
  Matrix.map_mul (f:=Int.castRingHom ℝ)

theorem castBlock_det (A : Sq r ℤ) : (castBlock A).det = (A.det:ℝ) :=
  (Int.cast_det A).symm

def castDiag (u : IntDiag r s) : Diag r s :=
  ⟨(castBlock u.val.1,castBlock u.val.2),by
    rw [castBlock_det,castBlock_det,← Int.cast_mul,u.property,Int.cast_one]⟩

def integerSign (δ : Bool) : ℤ := if δ then -1 else 1
def integerS (r : ℕ) (δ : Bool) : Sq r ℤ :=
  Matrix.diagonal fun i => if i.val = 0 then integerSign δ else 1

@[simp] theorem integerSign_sq (δ : Bool) : integerSign δ * integerSign δ = 1 := by
  cases δ <;> norm_num [integerSign]

@[simp] theorem integerS_cast (r : ℕ) (δ : Bool) : castBlock (integerS r δ) = S r δ := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [castBlock_apply,integerS,S,Matrix.diagonal_apply_eq]
    split <;> cases δ <;> simp [integerSign,determinantSign]
  · simp [integerS,S,h]

theorem integerS_det (hr : 0 < r) (δ : Bool) : (integerS r δ).det = integerSign δ := by
  rw [integerS,Matrix.det_diagonal,Finset.prod_eq_single (⟨0,hr⟩ : Fin r)]
  · simp
  · intro i _ hi
    exact if_neg fun h => hi (Fin.ext h)
  · simp

@[simp] theorem integerS_mul_self (r : ℕ) (δ : Bool) : integerS r δ * integerS r δ = 1 := by
  rw [integerS,Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin r => (if i.val = 0 then integerSign δ else 1) *
      (if i.val = 0 then integerSign δ else 1)) = fun _ => (1:ℤ) := by
    funext i
    split <;> simp
  rw [h]
  rfl

def signedIntPair (hr : 0 < r) (hs : 0 < s) (δ : Bool)
    (a : IntegerSL r) (d : IntegerSL s) : IntDiag r s :=
  ⟨(a.val * integerS r δ, d.val * integerS s δ),by
    rw [Matrix.det_mul,Matrix.det_mul,integerS_det hr,integerS_det hs,a.property,d.property,
      one_mul,integerSign_sq]⟩

theorem signedIntPair_exists (hr : 0 < r) (hs : 0 < s) (u : IntDiag r s) :
    ∃ (δ : Bool) (a : IntegerSL r) (d : IntegerSL s), signedIntPair hr hs δ a d = u := by
  have h : ∃ δ, u.val.1.det = integerSign δ ∧ u.val.2.det = integerSign δ := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp u.property with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨δ,ha,hd⟩ := h
  let a : IntegerSL r := ⟨u.val.1 * integerS r δ,by
    rw [Matrix.det_mul,ha,integerS_det hr,integerSign_sq]⟩
  let d : IntegerSL s := ⟨u.val.2 * integerS s δ,by
    rw [Matrix.det_mul,hd,integerS_det hs,integerSign_sq]⟩
  refine ⟨δ,a,d,Subtype.ext ?_⟩
  change (u.val.1 * integerS r δ * integerS r δ,u.val.2 * integerS s δ * integerS s δ) = _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,integerS_mul_self,integerS_mul_self,
    Matrix.mul_one,Matrix.mul_one]

theorem castDiag_signedIntPair (hr : 0 < r) (hs : 0 < s) (δ : Bool)
    (a : IntegerSL r) (d : IntegerSL s) :
    castDiag (signedIntPair hr hs δ a d) =
      diagonalPair hr hs (δ,0,integerCast r a,integerCast s d) := by
  apply Subtype.ext
  simp only [castDiag,signedIntPair,castBlock_mul,integerS_cast,diagonalPair,
    signedFrame,signedPart,neg_zero,zero_div,Real.exp_zero,one_smul]
  rfl

end LottTheorems.Simplex.Kim
