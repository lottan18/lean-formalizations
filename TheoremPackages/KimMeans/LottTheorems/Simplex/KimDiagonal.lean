import LottTheorems.Simplex.KimUpper
import LottTheorems.Simplex.KimCell

/-! # The diagonal matrices in the two-block parabolic

The common determinant sign is recorded by a Boolean. We put
α = exp t, so the determinant magnitudes of the two blocks are
α⁻¹ and α, respectively. Multiplication on the right by the
diagonal reflection S changes either component into SL. -/

noncomputable section
open Matrix MeasureTheory SimplexDensity.UnimodularSpace
namespace LottTheorems.Simplex.Kim

abbrev Diag (r s : ℕ) := {z : Sq r ℝ × Sq s ℝ // z.1.det * z.2.det = 1}
abbrev DiagCoords (r s : ℕ) := Bool × ℝ × RealSL r × RealSL s

def diagonalMeasure (r s : ℕ) : Measure (DiagCoords r s) :=
  Measure.count.prod (volume.prod ((haarMeasure r).prod (haarMeasure s)))

instance diagonalSigmaFinite (r s : ℕ) : SigmaFinite (diagonalMeasure r s) := by
  unfold diagonalMeasure
  infer_instance

variable {r s : ℕ}

def diagonalProd (x y : Diag r s) : Diag r s :=
  ⟨(x.val.1 * y.val.1, x.val.2 * y.val.2),by
    rw [Matrix.det_mul,Matrix.det_mul,mul_mul_mul_comm,x.property,y.property,one_mul]⟩

theorem diagonalProd_continuous (x : Diag r s) :
    Continuous (diagonalProd x) := by
  apply Continuous.subtype_mk
  exact (continuous_const.matrix_mul continuous_subtype_val.fst).prodMk
    (continuous_const.matrix_mul continuous_subtype_val.snd)

def determinantSign (δ : Bool) : ℝ := if δ then -1 else 1

def S (r : ℕ) (δ : Bool) : Sq r ℝ :=
  Matrix.diagonal fun i => if i.val = 0 then determinantSign δ else 1

@[simp] theorem determinantSign_mul_self (δ : Bool) : determinantSign δ * determinantSign δ = 1 := by
  cases δ <;> norm_num [determinantSign]

@[simp] theorem abs_determinantSign (δ : Bool) : |determinantSign δ| = 1 := by
  cases δ <;> norm_num [determinantSign]

theorem determinantSign_xor (δ ε : Bool) :
    determinantSign (Bool.xor δ ε) = determinantSign δ * determinantSign ε := by
  cases δ <;> cases ε <;> norm_num [determinantSign]

@[simp] theorem S_false (r : ℕ) : S r false = 1 := by
  simp [S,determinantSign]

theorem S_mul (r : ℕ) (δ ε : Bool) : S r δ * S r ε = S r (Bool.xor δ ε) := by
  rw [S,S,S,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i.val = 0 <;> simp [h,determinantSign_xor]

@[simp] theorem S_mul_self (r : ℕ) (δ : Bool) : S r δ * S r δ = 1 := by
  rw [S_mul]
  cases δ <;> exact S_false r

theorem S_det (hr : 0 < r) (δ : Bool) : (S r δ).det = determinantSign δ := by
  rw [S,Matrix.det_diagonal,Finset.prod_eq_single (⟨0,hr⟩ : Fin r)]
  · simp
  · intro i _ hi
    exact if_neg fun h => hi (Fin.ext h)
  · simp

def signedPart (δ : Bool) (t : ℝ) (A : Sq r ℝ) : Sq r ℝ :=
  Real.exp (t/r) • (A * S r δ)

theorem signedPart_det (hr : 0 < r) (δ : Bool) (t : ℝ) (A : Sq r ℝ) :
    (signedPart δ t A).det = Real.exp t * (A.det * determinantSign δ) := by
  rw [signedPart,Matrix.det_smul,Fintype.card_fin,← Real.exp_nat_mul,
    mul_div_cancel₀ _ (by positivity),Matrix.det_mul,S_det hr]

theorem signedPart_inverse (δ : Bool) (t : ℝ) (A : Sq r ℝ) :
    signedPart δ (-t) (signedPart δ t A) = A := by
  rw [signedPart,signedPart,Matrix.smul_mul,Matrix.mul_assoc,S_mul_self,Matrix.mul_one,
    smul_smul,← Real.exp_add,neg_div,neg_add_cancel,Real.exp_zero,one_smul]

theorem signedPart_continuous {X : Type*} [TopologicalSpace X]
    {δ : X → Bool} {t : X → ℝ} {A : X → Sq r ℝ} (hδ : Continuous δ)
    (ht : Continuous t) (hA : Continuous A) :
    Continuous fun x => signedPart (δ x) (t x) (A x) := by
  have hs : Continuous (S r) := continuous_of_discreteTopology
  exact (ht.div_const _).rexp.smul (hA.matrix_mul (hs.comp hδ))

def signedFrame (δ : Bool) (t : ℝ) (a : RealSL r) : Sq r ℝ := signedPart δ t a.val

theorem signedFrame_det (hr : 0 < r) (δ : Bool) (t : ℝ) (a : RealSL r) :
    (signedFrame δ t a).det = Real.exp t * determinantSign δ := by
  rw [signedFrame,signedPart_det hr,a.property,one_mul]

def normalizeFrame (hr : 0 < r) (δ : Bool) (t : ℝ) (A : Sq r ℝ)
    (h : A.det = Real.exp t * determinantSign δ) : RealSL r :=
  ⟨signedPart δ (-t) A,by
    rw [signedPart_det hr,h,mul_assoc,determinantSign_mul_self,mul_one,
      ← Real.exp_add,neg_add_cancel,Real.exp_zero]⟩

@[simp] theorem signedFrame_normalize (hr : 0 < r) (δ : Bool) (t : ℝ) (A : Sq r ℝ)
    (h : A.det = Real.exp t * determinantSign δ) :
    signedFrame δ t (normalizeFrame hr δ t A h) = A := by
  change signedPart δ t (signedPart δ (-t) A) = _
  simpa only [neg_neg] using signedPart_inverse δ (-t) A

def diagonalPair (hr : 0 < r) (hs : 0 < s) (y : DiagCoords r s) : Diag r s :=
  ⟨(signedFrame y.1 (-y.2.1) y.2.2.1, signedFrame y.1 y.2.1 y.2.2.2),by
    rw [signedFrame_det hr,signedFrame_det hs,mul_mul_mul_comm,determinantSign_mul_self,
      mul_one,← Real.exp_add,neg_add_cancel,Real.exp_zero]⟩

theorem diagonalPair_continuous (hr : 0 < r) (hs : 0 < s) :
    Continuous (diagonalPair hr hs) := by
  apply Continuous.subtype_mk
  exact (signedPart_continuous continuous_fst continuous_snd.fst.neg
    (continuous_subtype_val.comp continuous_snd.snd.fst)).prodMk
    (signedPart_continuous continuous_fst continuous_snd.fst
      (continuous_subtype_val.comp continuous_snd.snd.snd))

end LottTheorems.Simplex.Kim
