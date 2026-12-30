import SimplexDensity.Cut
import SimplexDensity.Fourier
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The manuscript's rectangular cut operators

The interval is `{1, ..., R}` through the coordinate map `Fin R → ℤ`.
All operator norms below are for counting-measure L² spaces.
-/

noncomputable section
set_option maxHeartbeats 800000
open scoped BigOperators
open WithLp

namespace SimplexDensity.CutOperator

section KernelPowers

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem kernelOperator_one_norm [Unique X] [Unique Y] :
    ‖kernelOperator (fun (_ : X) (_ : Y) => (1 : ℂ))‖ = 1 := by
  apply le_antisymm
  · simpa using kernelOperator_norm_le_card (fun (_ : X) (_ : Y) => (1 : ℂ))
      (fun _ _ => by simp)
  · let v : EuclideanSpace ℂ Y := toLp 2 (fun _ => 1)
    have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.norm_eq]
    have hout : kernelOperator (fun (_ : X) (_ : Y) => (1 : ℂ)) v =
        (toLp 2 (fun _ => 1) : EuclideanSpace ℂ X) := by
      ext i
      simp [kernelOperator_apply, v]
    have h := (kernelOperator (fun (_ : X) (_ : Y) => (1 : ℂ))).le_opNorm v
    simpa [hout, hv, EuclideanSpace.norm_eq] using h

/-- A kernel acting independently in each ambient coordinate. -/
def kernelPower (k : X → Y → ℂ) (d : ℕ) : (Fin d → X) → (Fin d → Y) → ℂ :=
  fun a b => ∏ c, k (a c) (b c)

/-- Tensorization, including the zero-coordinate base case, for actual finite kernels. -/
theorem kernelPower_norm (k : X → Y → ℂ) (d : ℕ) :
    ‖kernelOperator (kernelPower k d)‖ = ‖kernelOperator k‖ ^ d := by
  classical
  induction d with
  | zero =>
      have heq : kernelPower k 0 = fun _ _ => (1 : ℂ) := by
        funext a b
        simp [kernelPower]
      rw [heq, pow_zero]
      exact kernelOperator_one_norm
  | succ d ih =>
      let ex := Fin.consEquiv (fun _ : Fin (d + 1) => X)
      let ey := Fin.consEquiv (fun _ : Fin (d + 1) => Y)
      have h := kernelOperator_reindex_norm (kernelPower k (d + 1)) ex ey
      have heq : (fun a b => kernelPower k (d + 1) (ex a) (ey b)) =
          (fun (a : X × (Fin d → X)) (b : Y × (Fin d → Y)) =>
            k a.1 b.1 * kernelPower k d a.2 b.2) := by
        funext a b
        simp [ex, ey, kernelPower, Fin.prod_univ_succ]
      rw [heq, kernelOperator_product_norm, ih] at h
      rw [← h, pow_succ']

end KernelPowers

def coordinate {R : ℕ} (x : Fin R) : ℤ := (x.val : ℤ) + 1

abbrev VertexTuple (R s : ℕ) := Fin s → Fin R

/-- The one-dimensional rectangular kernel, with one frequency per crossing edge. -/
def rectangularKernel (R s t : ℕ) (θ : UnitAddTorus (Fin s × Fin t)) :
    VertexTuple R s → VertexTuple R t → ℂ :=
  fun a b => UnitAddTorus.mFourier
    (fun p => coordinate (a p.1) * coordinate (b p.2)) θ

/-- The rectangular cut operator on counting-measure L². -/
def rectangularOperator (R s t : ℕ) (θ : UnitAddTorus (Fin s × Fin t)) :
    EuclideanSpace ℂ (VertexTuple R t) →L[ℂ] EuclideanSpace ℂ (VertexTuple R s) :=
  kernelOperator (rectangularKernel R s t θ)

/-- The normalization `R^(-(s+t)/2)`, expressed without fractional exponent conventions. -/
def normalizedRectangularNorm (R s t : ℕ) (θ : UnitAddTorus (Fin s × Fin t)) : ℝ :=
  ‖rectangularOperator R s t θ‖ / Real.sqrt ((R : ℝ) ^ (s + t))

@[simp]
theorem rectangularKernel_norm (R s t : ℕ) (θ : UnitAddTorus (Fin s × Fin t))
    (a : VertexTuple R s) (b : VertexTuple R t) :
    ‖rectangularKernel R s t θ a b‖ = 1 := by
  simp [rectangularKernel, UnitAddTorus.mFourier, norm_prod,
    fourier_apply, Circle.norm_coe]

theorem rectangularOperator_norm_le (R s t : ℕ) (θ : UnitAddTorus (Fin s × Fin t)) :
    ‖rectangularOperator R s t θ‖ ≤ Real.sqrt ((R : ℝ) ^ (s + t)) := by
  have h := kernelOperator_norm_le_card (rectangularKernel R s t θ)
    (fun a b => (rectangularKernel_norm R s t θ a b).le)
  simpa [rectangularOperator, VertexTuple, Fintype.card_fun, ← pow_add] using h

theorem normalizedRectangularNorm_nonneg (R s t : ℕ)
    (θ : UnitAddTorus (Fin s × Fin t)) : 0 ≤ normalizedRectangularNorm R s t θ :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem normalizedRectangularNorm_le_one {R : ℕ} (hR : 0 < R) (s t : ℕ)
    (θ : UnitAddTorus (Fin s × Fin t)) : normalizedRectangularNorm R s t θ ≤ 1 := by
  have hden : 0 < Real.sqrt ((R : ℝ) ^ (s + t)) := by positivity
  exact (div_le_one hden).mpr (rectangularOperator_norm_le R s t θ)

theorem rectangularOperator_continuous (R s t : ℕ) :
    Continuous (rectangularOperator R s t) := by
  have hk : Continuous (rectangularKernel R s t) := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    exact (UnitAddTorus.mFourier
      (fun p : Fin s × Fin t => coordinate (a p.1) * coordinate (b p.2))).continuous
  exact continuous_kernelOperator.comp hk

theorem normalizedRectangularNorm_continuous (R s t : ℕ) :
    Continuous (normalizedRectangularNorm R s t) :=
  (continuous_norm.comp (rectangularOperator_continuous R s t)).div_const _

theorem normalizedRectangularNorm_rpow_integrable (R s t : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    MeasureTheory.Integrable (fun θ => normalizedRectangularNorm R s t θ ^ p)
      (torusMeasure (Fin s × Fin t)) :=
  ((normalizedRectangularNorm_continuous R s t).rpow_const (fun _ => Or.inr hp)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Dot-product kernel in `d` ambient coordinates, using a coordinate-first tuple. -/
def spatialKernel (R s t d : ℕ) (θ : UnitAddTorus (Fin s × Fin t)) :
    (Fin d → VertexTuple R s) → (Fin d → VertexTuple R t) → ℂ :=
  fun a b => UnitAddTorus.mFourier
    (fun p => ∑ c, coordinate (a c p.1) * coordinate (b c p.2)) θ

def spatialOperator (R s t d : ℕ) (θ : UnitAddTorus (Fin s × Fin t)) :
    EuclideanSpace ℂ (Fin d → VertexTuple R t) →L[ℂ]
      EuclideanSpace ℂ (Fin d → VertexTuple R s) :=
  kernelOperator (spatialKernel R s t d θ)

/-- Fourier characters turn the sum of coordinate dot products into a product. -/
theorem spatialKernel_eq_power (R s t d : ℕ) (θ : UnitAddTorus (Fin s × Fin t)) :
    spatialKernel R s t d θ = kernelPower (rectangularKernel R s t θ) d := by
  have hchar (f : Fin d → (Fin s × Fin t) → ℤ) (u : Finset (Fin d)) :
      UnitAddTorus.mFourier (∑ c ∈ u, f c) θ = ∏ c ∈ u, UnitAddTorus.mFourier (f c) θ := by
    induction u using Finset.induction_on with
    | empty => simp [UnitAddTorus.mFourier_zero]
    | insert c u hc ih =>
        simp [hc, UnitAddTorus.mFourier_add, ih]
  funext a b
  have hfreq : (fun p : Fin s × Fin t =>
      ∑ c, coordinate (a c p.1) * coordinate (b c p.2)) =
      ∑ c : Fin d, (fun p => coordinate (a c p.1) * coordinate (b c p.2)) := by
    funext p
    simp
  simp only [spatialKernel, rectangularKernel, kernelPower]
  rw [hfreq]
  exact hchar _ Finset.univ

/-- The exact tensorization identity for the manuscript's cut-operator norms. -/
theorem spatialOperator_norm (R s t d : ℕ) (θ : UnitAddTorus (Fin s × Fin t)) :
    ‖spatialOperator R s t d θ‖ = ‖rectangularOperator R s t θ‖ ^ d := by
  rw [spatialOperator, spatialKernel_eq_power]
  exact kernelPower_norm _ d

theorem spatialOperator_norm_normalized {R : ℕ} (hR : 0 < R) (s t d : ℕ)
    (θ : UnitAddTorus (Fin s × Fin t)) :
    ‖spatialOperator R s t d θ‖ =
      (Real.sqrt ((R : ℝ) ^ (s + t))) ^ d * normalizedRectangularNorm R s t θ ^ d := by
  have hden : Real.sqrt ((R : ℝ) ^ (s + t)) ≠ 0 := by positivity
  rw [spatialOperator_norm, normalizedRectangularNorm, ← mul_pow,
    mul_div_cancel₀ _ hden]

/-- The single-edge operator `e(θ r s)` on `[R]`. -/
def scalarKernel (R : ℕ) (θ : AddCircle (1 : ℝ)) : Fin R → Fin R → ℂ :=
  fun x y => fourier (coordinate x * coordinate y) θ

def scalarOperator (R : ℕ) (θ : AddCircle (1 : ℝ)) :
    EuclideanSpace ℂ (Fin R) →L[ℂ] EuclideanSpace ℂ (Fin R) :=
  kernelOperator (scalarKernel R θ)

def normalizedScalarNorm (R : ℕ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  ‖scalarOperator R θ‖ / R

theorem scalarKernel_norm (R : ℕ) (θ : AddCircle (1 : ℝ)) (x y : Fin R) :
    ‖scalarKernel R θ x y‖ = 1 := by
  simp [scalarKernel, fourier_apply, Circle.norm_coe]

theorem scalarOperator_norm_le (R : ℕ) (θ : AddCircle (1 : ℝ)) :
    ‖scalarOperator R θ‖ ≤ R := by
  have h := kernelOperator_norm_le_card (scalarKernel R θ)
    (fun x y => (scalarKernel_norm R θ x y).le)
  simpa [scalarOperator, ← pow_two] using h

theorem normalizedScalarNorm_nonneg (R : ℕ) (θ : AddCircle (1 : ℝ)) :
    0 ≤ normalizedScalarNorm R θ := div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)

theorem normalizedScalarNorm_le_one {R : ℕ} (hR : 0 < R) (θ : AddCircle (1 : ℝ)) :
    normalizedScalarNorm R θ ≤ 1 := by
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  exact (div_le_one hRp).mpr (scalarOperator_norm_le R θ)

theorem scalarOperator_continuous (R : ℕ) : Continuous (scalarOperator R) := by
  apply continuous_kernelOperator.comp
  exact continuous_pi fun x => continuous_pi fun y =>
    (fourier (coordinate x * coordinate y)).continuous

theorem normalizedScalarNorm_continuous (R : ℕ) : Continuous (normalizedScalarNorm R) :=
  (continuous_norm.comp (scalarOperator_continuous R)).div_const _

/-- Regroup a tuple into its tail (the block index) and head (the edge index). -/
def headTupleEquiv (R s : ℕ) : (Σ _ : VertexTuple R s, Fin R) ≃ VertexTuple R (s + 1) where
  toFun a := Fin.cons a.2 a.1
  invFun a := ⟨Fin.tail a, a 0⟩
  left_inv a := by cases a; simp
  right_inv a := by simp

def firstLeftPhase (R s t : ℕ) (θ : UnitAddTorus (Fin (s + 1) × Fin (t + 1)))
    (a : VertexTuple R s) (b : VertexTuple R t) (x : Fin R) : ℂ :=
  (∏ j : Fin t, fourier (coordinate x * coordinate (b j)) (θ (0, j.succ))) *
    ∏ i : Fin s, ∏ j : Fin t,
      fourier (coordinate (a i) * coordinate (b j)) (θ (i.succ, j.succ))

def firstRightPhase (R s t : ℕ) (θ : UnitAddTorus (Fin (s + 1) × Fin (t + 1)))
    (a : VertexTuple R s) (_b : VertexTuple R t) (y : Fin R) : ℂ :=
  ∏ i : Fin s, fourier (coordinate (a i) * coordinate y) (θ (i.succ, 0))

theorem firstLeftPhase_norm (R s t : ℕ)
    (θ : UnitAddTorus (Fin (s + 1) × Fin (t + 1)))
    (a : VertexTuple R s) (b : VertexTuple R t) (x : Fin R) :
    ‖firstLeftPhase R s t θ a b x‖ = 1 := by
  simp [firstLeftPhase, norm_prod, fourier_apply, Circle.norm_coe]

theorem firstRightPhase_norm (R s t : ℕ)
    (θ : UnitAddTorus (Fin (s + 1) × Fin (t + 1)))
    (a : VertexTuple R s) (b : VertexTuple R t) (y : Fin R) :
    ‖firstRightPhase R s t θ a b y‖ = 1 := by
  simp [firstRightPhase, norm_prod, fourier_apply, Circle.norm_coe]

/-- The explicit block phase identity isolating the crossing edge `(0,0)`. -/
theorem first_edge_factorization (R s t : ℕ)
    (θ : UnitAddTorus (Fin (s + 1) × Fin (t + 1)))
    (a : VertexTuple R s) (b : VertexTuple R t) (x y : Fin R) :
    rectangularKernel R (s + 1) (t + 1) θ (headTupleEquiv R s ⟨a, x⟩)
        (headTupleEquiv R t ⟨b, y⟩) =
      firstLeftPhase R s t θ a b x * scalarKernel R (θ (0, 0)) x y *
        firstRightPhase R s t θ a b y := by
  simp [rectangularKernel, UnitAddTorus.mFourier, Fintype.prod_prod_type,
    Fin.prod_univ_succ, headTupleEquiv, firstLeftPhase, firstRightPhase,
    scalarKernel, Finset.prod_mul_distrib]
  ring

/-- The unnormalized single-edge bound for the first crossing edge. -/
theorem first_edge_operator_bound (R s t : ℕ)
    (θ : UnitAddTorus (Fin (s + 1) × Fin (t + 1))) :
    ‖rectangularOperator R (s + 1) (t + 1) θ‖ ≤
      Real.sqrt ((R : ℝ) ^ (s + t)) * ‖scalarOperator R (θ (0, 0))‖ := by
  let k := fun a b => rectangularKernel R (s + 1) (t + 1) θ
    (headTupleEquiv R s a) (headTupleEquiv R t b)
  have hb := kernelOperator_single_edge_bound k (scalarKernel R (θ (0, 0)))
    (firstLeftPhase R s t θ) (firstRightPhase R s t θ)
    (firstLeftPhase_norm R s t θ) (firstRightPhase_norm R s t θ)
    (first_edge_factorization R s t θ)
  have hn := kernelOperator_reindex_norm (rectangularKernel R (s + 1) (t + 1) θ)
    (headTupleEquiv R s) (headTupleEquiv R t)
  rw [hn] at hb
  simpa [rectangularOperator, scalarOperator, VertexTuple, Fintype.card_fun,
    ← pow_add] using hb

/-- The normalized single-edge domination estimate for the first crossing edge. -/
theorem first_edge_normalized_bound {R : ℕ} (hR : 0 < R) (s t : ℕ)
    (θ : UnitAddTorus (Fin (s + 1) × Fin (t + 1))) :
    normalizedRectangularNorm R (s + 1) (t + 1) θ ≤ normalizedScalarNorm R (θ (0, 0)) := by
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  have hden : 0 < Real.sqrt ((R : ℝ) ^ ((s + 1) + (t + 1))) := by positivity
  have hfactor : Real.sqrt ((R : ℝ) ^ ((s + 1) + (t + 1))) =
      Real.sqrt ((R : ℝ) ^ (s + t)) * R := by
    have hexp : (s + 1) + (t + 1) = (s + t) + 2 := by omega
    rw [hexp, pow_add, Real.sqrt_mul (by positivity), Real.sqrt_sq hRp.le]
  apply (div_le_div_iff₀ hden hRp).mpr
  rw [hfactor]
  have hb := mul_le_mul_of_nonneg_right (first_edge_operator_bound R s t θ) hRp.le
  nlinarith only [hb]

/-- Vertex permutations reindex both the crossing frequencies and the kernel. -/
theorem rectangularKernel_permutation (R s t : ℕ)
    (θ : UnitAddTorus (Fin s × Fin t)) (ex : Fin s ≃ Fin s) (ey : Fin t ≃ Fin t)
    (a : VertexTuple R s) (b : VertexTuple R t) :
    rectangularKernel R s t (fun p => θ (ex p.1, ey p.2)) a b =
      rectangularKernel R s t θ
        (Equiv.piCongrLeft' (fun _ : Fin s => Fin R) ex a)
        (Equiv.piCongrLeft' (fun _ : Fin t => Fin R) ey b) := by
  unfold rectangularKernel UnitAddTorus.mFourier
  change (∏ p : Fin s × Fin t, _) = ∏ p : Fin s × Fin t, _
  exact Fintype.prod_equiv (Equiv.prodCongr ex ey) _ _ (fun p => by
    simp [Equiv.piCongrLeft', Prod.map])

/-- Relabeling the two sides of a cut leaves its operator norm unchanged. -/
theorem rectangularOperator_permutation_norm (R s t : ℕ)
    (θ : UnitAddTorus (Fin s × Fin t)) (ex : Fin s ≃ Fin s) (ey : Fin t ≃ Fin t) :
    ‖rectangularOperator R s t (fun p => θ (ex p.1, ey p.2))‖ =
      ‖rectangularOperator R s t θ‖ := by
  have hk : rectangularKernel R s t (fun p => θ (ex p.1, ey p.2)) =
      (fun a b => rectangularKernel R s t θ
        (Equiv.piCongrLeft' (fun _ : Fin s => Fin R) ex a)
        (Equiv.piCongrLeft' (fun _ : Fin t => Fin R) ey b)) := by
    funext a b
    exact rectangularKernel_permutation R s t θ ex ey a b
  rw [rectangularOperator, hk]
  exact kernelOperator_reindex_norm (rectangularKernel R s t θ)
    (Equiv.piCongrLeft' (fun _ : Fin s => Fin R) ex)
    (Equiv.piCongrLeft' (fun _ : Fin t => Fin R) ey)

/-- Every selected crossing edge controls the normalized rectangular cut norm. -/
theorem single_edge_normalized_bound {R : ℕ} (hR : 0 < R) (s t : ℕ)
    (θ : UnitAddTorus (Fin (s + 1) × Fin (t + 1))) (i : Fin (s + 1)) (j : Fin (t + 1)) :
    normalizedRectangularNorm R (s + 1) (t + 1) θ ≤ normalizedScalarNorm R (θ (i, j)) := by
  let ex := Equiv.swap (0 : Fin (s + 1)) i
  let ey := Equiv.swap (0 : Fin (t + 1)) j
  have h := first_edge_normalized_bound hR s t (fun p => θ (ex p.1, ey p.2))
  unfold normalizedRectangularNorm at h ⊢
  rw [rectangularOperator_permutation_norm R (s + 1) (t + 1) θ ex ey] at h
  simpa [ex, ey] using h

/-- Single-edge domination without choosing successor presentations for the cut sizes. -/
theorem single_edge_domination {R : ℕ} (hR : 0 < R) (s t : ℕ)
    (θ : UnitAddTorus (Fin s × Fin t)) (i : Fin s) (j : Fin t) :
    normalizedRectangularNorm R s t θ ≤ normalizedScalarNorm R (θ (i, j)) := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ s =>
      cases t with
      | zero => exact Fin.elim0 j
      | succ t => exact single_edge_normalized_bound hR s t θ i j

end SimplexDensity.CutOperator
