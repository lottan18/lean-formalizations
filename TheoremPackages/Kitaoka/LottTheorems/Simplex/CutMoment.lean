import LottTheorems.Simplex.CutTraceBound
import LottTheorems.Simplex.CutTracePaths
import LottTheorems.Simplex.CutMomentCount
import LottTheorems.Simplex.Orthogonality
import LottTheorems.Simplex.AnalyticKernel

/-! The rectangular cut moment and its reduction to the actual matrix-pair
count of Lemma B.1, using normalized Haar measure (§6.4). -/

namespace LottTheorems.Simplex
noncomputable section
open Finset Fintype Matrix MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate Matrix.Norms.L2Operator

variable {P s t : ℕ}

-- The trace identities are generic in the index type and use classical
-- equality for the identity matrix. Use that same matrix power here.
local instance (priority := high) classicalCutIndexEq {m n : ℕ} :
    DecidableEq (Fin m → Fin n) := fun a b => Classical.propDecidable (a = b)

theorem continuous_cutOpNorm {X Y : Type*} [Fintype X] [Fintype Y] :
    Continuous (cutOpNorm : Matrix X Y ℂ → ℝ) := by
  exact continuous_norm

private def outerCutFrequency (x : Fin s → Fin P) (y : Fin t → Fin P)
    (i : Fin s × Fin t) : ℤ := ((x i.1).val+1) * ((y i.2).val+1)

/-- The torus representation of the one-dimensional bilinear cut kernel. -/
def torusCutKernel (P : ℕ) {s t : ℕ} (θ : UnitAddTorus (Fin s × Fin t)) :
    Matrix (Fin s → Fin P) (Fin t → Fin P) ℂ := fun x y => mFourier (outerCutFrequency x y) θ

/-- Lifting each torus coordinate to a real representative gives the
ordinary quadratic exponential from the statement of the rectangular estimate. -/
theorem torusCutKernel_real (P : ℕ) (θ : Fin s × Fin t → ℝ)
    (x : Fin s → Fin P) (y : Fin t → Fin P) :
    torusCutKernel P (fun e => (θ e : UnitAddCircle)) x y =
      CircleMethod.stdExp (∑ e, θ e * ((x e.1).val+1) * ((y e.2).val+1)) := by
  let F (e : Fin s × Fin t) : ℝ := θ e * ((x e.1).val+1) * ((y e.2).val+1)
  have hp (a : Finset (Fin s × Fin t)) : ∏ e ∈ a, CircleMethod.stdExp (F e) =
      CircleMethod.stdExp (∑ e ∈ a, F e) := by
    induction a using Finset.induction_on with
    | empty => simp
    | insert e a he ih => simp [he, ih, CircleMethod.stdExp_add]
  change (∏ e, fourier (outerCutFrequency x y e) (θ e : UnitAddCircle)) = _
  change (∏ e, fourier (outerCutFrequency x y e) (θ e : UnitAddCircle)) = CircleMethod.stdExp (∑ e, F e)
  rw [← hp Finset.univ]
  apply Finset.prod_congr rfl
  intro e _
  rw [fourier_coe_apply, CircleMethod.stdExp_def]
  congr 1
  simp [outerCutFrequency, F]
  ring

private def crossFrequency (x x' : Fin s → Fin P) (y : Fin t → Fin P)
    (e : Fin s × Fin t) : ℤ := ((x e.1).val - (x' e.1).val : ℤ) * ((y e.2).val+1)

private theorem cutGram_entry (θ : UnitAddTorus (Fin s × Fin t)) (x x' : Fin s → Fin P) :
    (torusCutKernel P θ * (torusCutKernel P θ).conjTranspose) x x' =
      ∑ y : Fin t → Fin P, mFourier (crossFrequency x x' y) θ := by
  rw [Matrix.mul_apply]
  change ∑ y, mFourier (outerCutFrequency x y) θ *
    conj (mFourier (outerCutFrequency x' y) θ) = _
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mFourier_neg, ← mFourier_add]
  congr 2
  funext e
  simp [outerCutFrequency, crossFrequency]
  ring

private theorem mFourier_sum_finset {E I : Type*} [Fintype E] (s : Finset I) (f : I → E → ℤ)
    (θ : UnitAddTorus E) : mFourier (∑ i ∈ s, f i) θ = ∏ i ∈ s, mFourier (f i) θ := by
  induction s using Finset.induction_on with
  | empty => simp [mFourier_zero]
  | insert i s h ih => simp [h, mFourier_add, ih]

def loopFrequency {n : ℕ} (z : CutPaths s n P × CutPaths t n P)
    (e : Fin s × Fin t) : ℤ := cutLoopFrequency z.1 z.2 e.1 e.2

/-- A single expanded trace term is the Fourier character of the cyclic
integer frequency. -/
private theorem tracePath_phase {n : ℕ} (θ : UnitAddTorus (Fin s × Fin t))
    (x : CutPaths s n P) (y : CutPaths t n P) :
    (∏ k : Fin n, mFourier (crossFrequency (x k.castSucc) (x k.succ) (y k.castSucc)) θ) *
      mFourier (crossFrequency (x (Fin.last n)) (x 0) (y (Fin.last n))) θ =
      mFourier (loopFrequency (x,y)) θ := by
  rw [← mFourier_sum_finset, ← mFourier_add]
  congr 2
  funext e
  simp [loopFrequency, cutLoopFrequency, cutPathU, crossFrequency, Finset.sum_apply]

theorem cutGram_trace_expansion (P s t n : ℕ) (θ : UnitAddTorus (Fin s × Fin t)) :
    (((torusCutKernel P θ) * (torusCutKernel P θ).conjTranspose)^(n+1)).trace =
      ∑ z : CutPaths s n P × CutPaths t n P, mFourier (loopFrequency z) θ := by
  refine (trace_pow_eq_sum_cyclic (torusCutKernel P θ * (torusCutKernel P θ).conjTranspose) n).trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [cutGram_entry]
  rw [prod_sum_with_last]
  exact Finset.sum_congr rfl fun y _ => tracePath_phase θ x y

/-- Haar orthogonality makes the trace integral exactly the number of closed
paths with zero crossing frequency. -/
theorem integral_cutGram_trace (P s t n : ℕ) :
    (∫ θ : UnitAddTorus (Fin s × Fin t),
      (((torusCutKernel P θ) * (torusCutKernel P θ).conjTranspose)^(n+1)).trace) =
    ((Finset.univ.filter (fun z : CutPaths s n P × CutPaths t n P =>
      ∀ i j, cutLoopFrequency z.1 z.2 i j = 0)).card : ℂ) := by
  simp_rw [cutGram_trace_expansion]
  rw [integral_finsetSum]
  · have h (z : CutPaths s n P × CutPaths t n P) :
        (∫ θ : UnitAddTorus (Fin s × Fin t), mFourier (loopFrequency z) θ) =
          if (∀ i j, cutLoopFrequency z.1 z.2 i j = 0) then 1 else 0 := by
      have he : loopFrequency z = 0 ↔ ∀ i j, cutLoopFrequency z.1 z.2 i j = 0 :=
        ⟨fun H i j => congrFun H (i,j), fun H => funext fun e => H e.1 e.2⟩
      simpa only [sub_zero, he] using integral_edgePhase (loopFrequency z) 0
    simp_rw [h]
    simp
  · intro z _
    exact integrableOn_univ.mp ((mFourier _).continuous.continuousOn.integrableOn_compact isCompact_univ)

set_option maxHeartbeats 1000000 in
/-- The rectangular moment reduces to Lemma B.1 with the factor P^(s+t)
for the two free anchors. For the paper take n = K+1. -/
theorem rectangular_cut_moment_le_matrix_count (P s t n : ℕ) [NeZero P] :
    (∫ θ : UnitAddTorus (Fin s × Fin t), cutOpNorm (torusCutKernel P θ)^(2*(n+1))) ≤
      (P : ℝ) ^ (s+t) * (orthogonalMatrixPairs s t n P).card := by
  let G (θ : UnitAddTorus (Fin s × Fin t)) :=
    (((torusCutKernel P θ) * (torusCutKernel P θ).conjTranspose)^(n+1)).trace
  have hK : Continuous (torusCutKernel P (s := s) (t := t)) :=
    continuous_matrix fun x y => (mFourier _).continuous
  have h₁ : Continuous (fun θ : UnitAddTorus (Fin s × Fin t) =>
      cutOpNorm (torusCutKernel P θ)^(2*(n+1))) := ((continuous_cutOpNorm.comp hK).pow _)
  have hg : Continuous G := by
    change Continuous (fun θ : UnitAddTorus (Fin s × Fin t) =>
      (((torusCutKernel P θ) * (torusCutKernel P θ).conjTranspose)^(n+1)).trace)
    simp_rw [cutGram_trace_expansion]
    exact continuous_finsetSum _ fun _ _ => (mFourier _).continuous
  have hint {E : Type} [NormedAddCommGroup E] {f : UnitAddTorus (Fin s × Fin t) → E}
      (hf : Continuous f) : Integrable f volume :=
    integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)
  calc
    _ ≤ ∫ θ, (G θ).re := integral_mono (hint h₁) (hint (Complex.continuous_re.comp hg))
      (fun θ => cutOpNorm_pow_le_trace (torusCutKernel P θ) (n+1))
    _ = (∫ θ, G θ).re := integral_re (f := G) (hint hg)
    _ ≤ _ := by
      rw [show (∫ θ, G θ) = _ from integral_cutGram_trace P s t n, Complex.natCast_re]
      exact_mod_cast card_cutLoopSolutions_le s t n P

/-- The normalization R^{-K/2} in the manuscript. -/
def normalizedTorusCutNorm (P : ℕ) {s t : ℕ} (θ : UnitAddTorus (Fin s × Fin t)) : ℝ :=
  cutOpNorm (torusCutKernel P θ) / Real.sqrt ((P : ℝ)^(s+t))

/-- The rectangular estimate in Lemma 4.1 from the bound of Lemma B.1,
including its exact saving of two powers of P per crossing edge. -/
theorem rectangular_moment_of_matrix_bound (P s t n : ℕ) [NeZero P]
    (C : ℝ) (hdim : 2*s*t ≤ n*(s+t))
    (hcount : ((orthogonalMatrixPairs s t n P).card : ℝ) ≤
      C * (P : ℝ)^(n*(s+t)-2*s*t)) :
    (∫ θ : UnitAddTorus (Fin s × Fin t), normalizedTorusCutNorm P θ^(2*(n+1))) ≤
      C / (P : ℝ)^(2*s*t) := by
  have hp : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hpow : (Real.sqrt ((P : ℝ)^(s+t)))^(2*(n+1)) = (P : ℝ)^((s+t)*(n+1)) := by
    rw [pow_mul, Real.sq_sqrt (by positivity), ← pow_mul]
  simp_rw [normalizedTorusCutNorm, div_pow, hpow]
  rw [integral_div]
  calc
    _ ≤ ((P : ℝ)^(s+t) * (C * (P : ℝ)^(n*(s+t)-2*s*t))) / (P : ℝ)^((s+t)*(n+1)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (rectangular_cut_moment_le_matrix_count P s t n).trans
        (mul_le_mul_of_nonneg_left hcount (by positivity))
    _ = _ := by
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      rw [show (P : ℝ)^(s+t) * (C * (P : ℝ)^(n*(s+t)-2*s*t)) * (P : ℝ)^(2*s*t) =
        C * (P : ℝ)^((s+t) + ((n*(s+t)-2*s*t) + 2*s*t)) by simp [pow_add]; ring]
      rw [Nat.sub_add_cancel hdim]
      congr 2
      ring

end
end LottTheorems.Simplex
