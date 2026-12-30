import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite cut-operator reduction

This file proves the Hilbert-space estimate underlying the manuscript's
cut reduction, and specializes it to arbitrary finite complex kernels.
The finite spaces use counting measure (the Euclidean/L² norm), not the
supremum norm on an ordinary function type.
-/

noncomputable section

open scoped BigOperators TensorProduct
open ComplexConjugate WithLp

namespace SimplexDensity

section Hilbert

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Cauchy--Schwarz followed by the operator norm estimate. -/
theorem cut_pairing_bound (T : F →L[ℂ] E) (x : E) (y : F) :
    ‖inner ℂ x (T y)‖ ≤ ‖T‖ * ‖x‖ * ‖y‖ := by
  calc
    ‖inner ℂ x (T y)‖ ≤ ‖x‖ * ‖T y‖ := norm_inner_le_norm x (T y)
    _ ≤ ‖x‖ * (‖T‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg x)
    _ = ‖T‖ * ‖x‖ * ‖y‖ := by ring

/-- Unitary changes of the two inputs preserve the cut bound. -/
theorem cut_pairing_unitary_bound (T : F →L[ℂ] E)
    (U : E ≃ₗᵢ[ℂ] E) (V : F ≃ₗᵢ[ℂ] F) (x : E) (y : F) :
    ‖inner ℂ (U x) (T (V y))‖ ≤ ‖T‖ * ‖x‖ * ‖y‖ := by
  simpa only [U.norm_map, V.norm_map] using cut_pairing_bound T (U x) (V y)

/-- Multiplying an operator on either side by a linear isometry equivalence
preserves its operator norm. -/
theorem operator_norm_unitary_factors {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (T : F →L[ℂ] E) (T' : F' →L[ℂ] E')
    (U : E ≃ₗᵢ[ℂ] E') (V : F' ≃ₗᵢ[ℂ] F)
    (h : ∀ y, T' y = U (T (V y))) : ‖T'‖ = ‖T‖ := by
  apply le_antisymm
  · apply T'.opNorm_le_bound (norm_nonneg _)
    intro y
    rw [h, U.norm_map]
    simpa only [V.norm_map] using T.le_opNorm (V y)
  · apply T.opNorm_le_bound (norm_nonneg _)
    intro y
    have hb := T'.le_opNorm (V.symm y)
    simpa only [h, V.apply_symm_apply, U.norm_map, V.symm.norm_map] using hb

end Hilbert

section TensorNorm

variable {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Exact multiplicativity of the operator norm on Hilbert tensor products. -/
theorem tensor_operator_norm (T : E →L[ℂ] F) (S : G →L[ℂ] H) :
    ‖TensorProduct.mapL T S‖ = ‖T‖ * ‖S‖ := by
  apply le_antisymm (TensorProduct.norm_mapL_le T S)
  let M := ‖TensorProduct.mapL T S‖
  have hM : 0 ≤ M := norm_nonneg (TensorProduct.mapL T S)
  have hxy (x : E) (y : G) : ‖T x‖ * ‖S y‖ ≤ M * (‖x‖ * ‖y‖) := by
    simpa only [TensorProduct.mapL_tmul, TensorProduct.norm_tmul] using
      (TensorProduct.mapL T S).le_opNorm (x ⊗ₜ[ℂ] y)
  have hy (y : G) : ‖T‖ * ‖S y‖ ≤ M * ‖y‖ := by
    have hb : ‖(‖S y‖ : ℂ) • T‖ ≤ M * ‖y‖ := by
      apply ((‖S y‖ : ℂ) • T).opNorm_le_bound
        (mul_nonneg hM (norm_nonneg y))
      intro x
      have hx := hxy x y
      simpa [norm_smul, mul_comm, mul_left_comm, mul_assoc] using hx
    simpa [norm_smul, mul_comm] using hb
  have hb : ‖(‖T‖ : ℂ) • S‖ ≤ M := by
    apply ((‖T‖ : ℂ) • S).opNorm_le_bound hM
    intro y
    simpa [norm_smul] using hy y
  simpa [norm_smul] using hb

end TensorNorm

section FiniteKernel

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- A finite kernel as an operator between the appropriate L² spaces. -/
def kernelOperator (k : X → Y → ℂ) :
    EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin k)

@[simp]
theorem kernelOperator_apply (k : X → Y → ℂ) (v : EuclideanSpace ℂ Y) (i : X) :
    kernelOperator k v i = ∑ j, k i j * v j := rfl

/-- A finite kernel depends continuously on its entries, in operator norm. -/
theorem continuous_kernelOperator : Continuous (@kernelOperator X Y _ _ _) := by
  let L : (X → Y → ℂ) →ₗ[ℂ]
      (EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  exact L.continuous_of_finiteDimensional

/-- Multiplication by a pointwise unit-modulus phase preserves the L² norm. -/
theorem l2_norm_phase (p f : X → ℂ) (hp : ∀ i, ‖p i‖ = 1) :
    ‖(toLp 2 (fun i => p i * f i) : EuclideanSpace ℂ X)‖ =
      ‖(toLp 2 f : EuclideanSpace ℂ X)‖ := by
  simp only [EuclideanSpace.norm_eq, norm_mul, hp, one_mul]

/-- Complex conjugation preserves the L² norm. -/
theorem l2_norm_conjugate (f : X → ℂ) :
    ‖(toLp 2 (fun i => conj (f i)) : EuclideanSpace ℂ X)‖ =
      ‖(toLp 2 f : EuclideanSpace ℂ X)‖ := by
  simp only [EuclideanSpace.norm_eq, Complex.norm_conj]

/-- Pointwise multiplication by unit-modulus complex numbers, as a unitary equivalence. -/
def phaseIsometryEquiv (p : X → ℂ) (hp : ∀ i, ‖p i‖ = 1) :
    EuclideanSpace ℂ X ≃ₗᵢ[ℂ] EuclideanSpace ℂ X where
  toLinearEquiv :=
    { toFun := fun v => toLp 2 (fun i => p i * v i)
      invFun := fun v => toLp 2 (fun i => (p i)⁻¹ * v i)
      map_add' := by
        intro u v
        ext i
        simp [mul_add]
      map_smul' := by
        intro c v
        ext i
        simp [mul_left_comm]
      left_inv := by
        intro v
        ext i
        have hi : p i ≠ 0 := by
          intro hzero
          have hc := hp i
          simp [hzero] at hc
        simp [hi]
      right_inv := by
        intro v
        ext i
        have hi : p i ≠ 0 := by
          intro hzero
          have hc := hp i
          simp [hzero] at hc
        simp [hi] }
  norm_map' := by
    intro v
    simpa using l2_norm_phase p (ofLp v) hp

@[simp]
theorem phaseIsometryEquiv_apply (p : X → ℂ) (hp : ∀ i, ‖p i‖ = 1)
    (v : EuclideanSpace ℂ X) (i : X) :
    phaseIsometryEquiv p hp v i = p i * v i := rfl

/-- The phase factorization of a finite kernel is an exact unitary factorization. -/
theorem kernelOperator_phase_factorization (k : X → Y → ℂ)
    (p : X → ℂ) (q : Y → ℂ) (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ j, ‖q j‖ = 1)
    (v : EuclideanSpace ℂ Y) :
    kernelOperator (fun i j => p i * k i j * q j) v =
      phaseIsometryEquiv p hp (kernelOperator k (phaseIsometryEquiv q hq v)) := by
  ext i
  simp [kernelOperator_apply, Finset.mul_sum, mul_assoc]

/-- One-sided phases do not change a finite kernel's operator norm. -/
theorem kernelOperator_phase_norm (k : X → Y → ℂ)
    (p : X → ℂ) (q : Y → ℂ) (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ j, ‖q j‖ = 1) :
    ‖kernelOperator (fun i j => p i * k i j * q j)‖ = ‖kernelOperator k‖ := by
  exact operator_norm_unitary_factors (kernelOperator k) _
    (phaseIsometryEquiv p hp) (phaseIsometryEquiv q hq)
    (kernelOperator_phase_factorization k p q hp hq)

omit [DecidableEq Y] in
/-- The L² norm of a separated product factors; iterating this handles vertex inputs. -/
theorem l2_norm_product (f : X → ℂ) (g : Y → ℂ) :
    ‖(toLp 2 (fun z : X × Y => f z.1 * g z.2) : EuclideanSpace ℂ (X × Y))‖ =
      ‖(toLp 2 f : EuclideanSpace ℂ X)‖ * ‖(toLp 2 g : EuclideanSpace ℂ Y)‖ := by
  have hsq :
      ‖(toLp 2 (fun z : X × Y => f z.1 * g z.2) : EuclideanSpace ℂ (X × Y))‖ ^ 2 =
        (‖(toLp 2 f : EuclideanSpace ℂ X)‖ * ‖(toLp 2 g : EuclideanSpace ℂ Y)‖) ^ 2 := by
    simp [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hnonneg := mul_nonneg (norm_nonneg (toLp 2 f : EuclideanSpace ℂ X))
    (norm_nonneg (toLp 2 g : EuclideanSpace ℂ Y))
  have hprod := norm_nonneg
    (toLp 2 (fun z : X × Y => f z.1 * g z.2) : EuclideanSpace ℂ (X × Y))
  nlinarith

/-- The finite bilinear form, including arbitrary phases on either side. -/
def finiteCutForm (k : X → Y → ℂ) (p : X → ℂ) (q : Y → ℂ)
    (f : X → ℂ) (g : Y → ℂ) : ℂ :=
  ∑ i, ∑ j, (p i * f i) * k i j * (q j * g j)

/-- A kernel form is exactly an inner product after conjugating the left input. -/
theorem finiteCutForm_eq_inner (k : X → Y → ℂ) (p : X → ℂ) (q : Y → ℂ)
    (f : X → ℂ) (g : Y → ℂ) :
    finiteCutForm k p q f g =
      inner ℂ (toLp 2 (fun i => conj (p i * f i)))
        (kernelOperator k (toLp 2 (fun j => q j * g j))) := by
  simp [finiteCutForm, PiLp.inner_apply, kernelOperator_apply,
    Finset.mul_sum, mul_left_comm, mul_comm]

/-- Finite cut reduction with both one-sided phases retained explicitly.

This is the operator estimate used in the manuscript before tensorization.
The two finite index types can themselves be products of vertex spaces.
-/
theorem finiteCutForm_bound (k : X → Y → ℂ) (p : X → ℂ) (q : Y → ℂ)
    (f : X → ℂ) (g : Y → ℂ)
    (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ j, ‖q j‖ = 1) :
    ‖finiteCutForm k p q f g‖ ≤
      ‖kernelOperator k‖ * ‖(toLp 2 f : EuclideanSpace ℂ X)‖ *
        ‖(toLp 2 g : EuclideanSpace ℂ Y)‖ := by
  rw [finiteCutForm_eq_inner]
  have h := cut_pairing_bound (kernelOperator k)
    (toLp 2 (fun i => conj (p i * f i))) (toLp 2 (fun j => q j * g j))
  rw [l2_norm_conjugate, l2_norm_phase p f hp, l2_norm_phase q g hq] at h
  exact h

/-- Cauchy--Schwarz for one row of a finite kernel. -/
theorem kernelOperator_row_bound (k : X → Y → ℂ)
    (v : EuclideanSpace ℂ Y) (i : X) :
    ‖kernelOperator k v i‖ ≤
      ‖(toLp 2 (k i) : EuclideanSpace ℂ Y)‖ * ‖v‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (toLp 2 (fun j => conj (k i j)) : EuclideanSpace ℂ Y) v
  rw [l2_norm_conjugate] at h
  have heq : inner ℂ (toLp 2 (fun j => conj (k i j))) v = kernelOperator k v i := by
    simp [PiLp.inner_apply, kernelOperator_apply, mul_comm]
  rw [heq] at h
  exact h

/-- The squared Hilbert--Schmidt norm of a finite kernel. -/
def kernelHSNormSq (k : X → Y → ℂ) : ℝ := ∑ i, ∑ j, ‖k i j‖ ^ 2

omit [DecidableEq Y] in
theorem kernelHSNormSq_nonneg (k : X → Y → ℂ) : 0 ≤ kernelHSNormSq k := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- An explicit finite-dimensional Hilbert--Schmidt bound. -/
theorem kernelOperator_norm_le_hilbertSchmidt (k : X → Y → ℂ) :
    ‖kernelOperator k‖ ≤ Real.sqrt (kernelHSNormSq k) := by
  apply (kernelOperator k).opNorm_le_bound (Real.sqrt_nonneg _)
  intro v
  have hsq : ‖kernelOperator k v‖ ^ 2 ≤ kernelHSNormSq k * ‖v‖ ^ 2 := by
    calc
      ‖kernelOperator k v‖ ^ 2 = ∑ i, ‖kernelOperator k v i‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq _
      _ ≤ ∑ i, (‖(toLp 2 (k i) : EuclideanSpace ℂ Y)‖ * ‖v‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [pow_two] using
          mul_self_le_mul_self (norm_nonneg _) (kernelOperator_row_bound k v i)
      _ = kernelHSNormSq k * ‖v‖ ^ 2 := by
        simp [mul_pow, EuclideanSpace.norm_sq_eq, kernelHSNormSq, Finset.sum_mul]
  have hsqrt := Real.sq_sqrt (kernelHSNormSq_nonneg k)
  have hnonneg := mul_nonneg (Real.sqrt_nonneg (kernelHSNormSq k)) (norm_nonneg v)
  have hn := norm_nonneg (kernelOperator k v)
  nlinarith

/-- Kernels whose entries have modulus at most one have normalized norm at most one. -/
theorem kernelOperator_norm_le_card (k : X → Y → ℂ)
    (hk : ∀ i j, ‖k i j‖ ≤ 1) :
    ‖kernelOperator k‖ ≤ Real.sqrt ((Fintype.card X : ℝ) * Fintype.card Y) := by
  apply (kernelOperator_norm_le_hilbertSchmidt k).trans
  apply Real.sqrt_le_sqrt
  calc
    kernelHSNormSq k ≤ ∑ _i : X, ∑ _j : Y, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h := mul_self_le_mul_self (norm_nonneg (k i j)) (hk i j)
      simpa [pow_two] using h
    _ = (Fintype.card X : ℝ) * Fintype.card Y := by simp

/-- Relabeling finite rows and columns preserves the L² operator norm. -/
theorem kernelOperator_reindex_norm {X' Y' : Type*} [Fintype X'] [Fintype Y']
    [DecidableEq Y'] (k : X → Y → ℂ) (ex : X' ≃ X) (ey : Y' ≃ Y) :
    ‖kernelOperator (fun i j => k (ex i) (ey j))‖ = ‖kernelOperator k‖ := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ex.symm
  let V := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ey
  apply operator_norm_unitary_factors (kernelOperator k) _ U V
  intro v
  ext i
  change (∑ j, k (ex i) (ey j) * v j) = ∑ j, k (ex i) j * v (ey.symm j)
  exact Fintype.sum_equiv ey _ _ (fun j => by simp)

end FiniteKernel

section BlockSchur

variable {A B E F : Type*} [Fintype A] [Fintype B]
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F]

omit [Fintype A] [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F] in
/-- Squared triangle inequality combined with finite Cauchy--Schwarz. -/
theorem norm_sum_sq_le_card_sum (z : B → E) :
    ‖∑ b, z b‖ ^ 2 ≤ (Fintype.card B : ℝ) * ∑ b, ‖z b‖ ^ 2 := by
  calc
    ‖∑ b, z b‖ ^ 2 ≤ (∑ b, ‖z b‖) ^ 2 := by
      simpa only [pow_two] using
        mul_self_le_mul_self (norm_nonneg _) (norm_sum_le Finset.univ z)
    _ ≤ (Fintype.card B : ℝ) * ∑ b, ‖z b‖ ^ 2 := by
      simpa only [mul_one, one_pow, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, mul_comm] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ‖z b‖) (fun _ => (1 : ℝ))

/-- The action estimate in block Schur's test, for arbitrary normed-space blocks. -/
theorem block_schur_action_bound (T : A → B → F →L[ℂ] E) (M : ℝ)
    (hM : 0 ≤ M) (hT : ∀ a b, ‖T a b‖ ≤ M)
    (v : PiLp 2 (fun _ : B => F)) :
    ‖(toLp 2 (fun a => ∑ b, T a b (v b)) : PiLp 2 (fun _ : A => E))‖ ≤
      Real.sqrt ((Fintype.card A : ℝ) * Fintype.card B) * M * ‖v‖ := by
  have hrow (a : A) :
      ‖∑ b, T a b (v b)‖ ^ 2 ≤ (Fintype.card B : ℝ) * M ^ 2 * ‖v‖ ^ 2 := by
    calc
      ‖∑ b, T a b (v b)‖ ^ 2 ≤
          (Fintype.card B : ℝ) * ∑ b, ‖T a b (v b)‖ ^ 2 :=
        norm_sum_sq_le_card_sum _
      _ ≤ (Fintype.card B : ℝ) * ∑ b, (M * ‖v b‖) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro b _
        have hb : ‖T a b (v b)‖ ≤ M * ‖v b‖ :=
          (T a b).le_opNorm (v b) |>.trans
            (mul_le_mul_of_nonneg_right (hT a b) (norm_nonneg _))
        simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg _) hb
      _ = (Fintype.card B : ℝ) * M ^ 2 * ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [mul_pow, ← Finset.mul_sum]
        ring
  have hsq :
      ‖(toLp 2 (fun a => ∑ b, T a b (v b)) : PiLp 2 (fun _ : A => E))‖ ^ 2 ≤
        ((Fintype.card A : ℝ) * Fintype.card B) * M ^ 2 * ‖v‖ ^ 2 := by
    calc
      _ = ∑ a, ‖∑ b, T a b (v b)‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
      _ ≤ ∑ _a : A, (Fintype.card B : ℝ) * M ^ 2 * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hrow a
      _ = _ := by simp [mul_assoc]
  have hcard : 0 ≤ (Fintype.card A : ℝ) * Fintype.card B :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsqrt := Real.sq_sqrt hcard
  have hright : 0 ≤ Real.sqrt ((Fintype.card A : ℝ) * Fintype.card B) * M * ‖v‖ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM) (norm_nonneg _)
  have hleft := norm_nonneg
    (toLp 2 (fun a => ∑ b, T a b (v b)) : PiLp 2 (fun _ : A => E))
  have hsq' :
      ‖(toLp 2 (fun a => ∑ b, T a b (v b)) : PiLp 2 (fun _ : A => E))‖ ^ 2 ≤
        (Real.sqrt ((Fintype.card A : ℝ) * Fintype.card B) * M * ‖v‖) ^ 2 := by
    simpa only [mul_pow, hsqrt] using hsq
  nlinarith only [hsq', hleft, hright]

/-- Block Schur's test for the operator norm, including rectangular block arrays. -/
theorem block_schur_norm_bound (T : A → B → F →L[ℂ] E)
    (U : PiLp 2 (fun _ : B => F) →L[ℂ] PiLp 2 (fun _ : A => E))
    (hU : ∀ v a, U v a = ∑ b, T a b (v b))
    (M : ℝ) (hM : 0 ≤ M) (hT : ∀ a b, ‖T a b‖ ≤ M) :
    ‖U‖ ≤ Real.sqrt ((Fintype.card A : ℝ) * Fintype.card B) * M := by
  apply U.opNorm_le_bound (mul_nonneg (Real.sqrt_nonneg _) hM)
  intro v
  have heq : U v = toLp 2 (fun a => ∑ b, T a b (v b)) := by
    ext a
    exact hU v a
  rw [heq]
  exact block_schur_action_bound T M hM hT v

end BlockSchur

section FiniteBlockKernel

variable {A B I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [DecidableEq B] [DecidableEq J]

/-- Block Schur's test applied to a finite complex kernel, with the grouping
of row and column variables implemented by the L² currying isometries. -/
theorem kernelOperator_block_schur
    (k : (Σ _ : A, I) → (Σ _ : B, J) → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hblocks : ∀ a b, ‖kernelOperator (fun i j => k ⟨a, i⟩ ⟨b, j⟩)‖ ≤ M) :
    ‖kernelOperator k‖ ≤ Real.sqrt ((Fintype.card A : ℝ) * Fintype.card B) * M := by
  let ca := LinearIsometryEquiv.piLpCurry ℂ 2 (fun _ : A => fun _ : I => ℂ)
  let cb := LinearIsometryEquiv.piLpCurry ℂ 2 (fun _ : B => fun _ : J => ℂ)
  let T := fun a b => kernelOperator (fun i j => k ⟨a, i⟩ ⟨b, j⟩)
  apply (kernelOperator k).opNorm_le_bound (mul_nonneg (Real.sqrt_nonneg _) hM)
  intro v
  have hb := block_schur_action_bound T M hM hblocks (cb v)
  have heq :
      (toLp 2 (fun a => ∑ b, T a b ((cb v) b)) :
        PiLp 2 (fun _ : A => EuclideanSpace ℂ I)) = ca (kernelOperator k v) := by
    ext a i
    simp [T, ca, cb, kernelOperator_apply, WithLp.ofLp_sum,
      Finset.sum_apply, Sigma.curry, Fintype.sum_sigma]
  rw [heq, ca.norm_map, cb.norm_map] at hb
  exact hb

/-- Single-edge domination in its finite block form: if each block differs
from one fixed edge kernel only by one-sided unit phases, the norm of the
full kernel is at most the square root of the block count times the edge norm. -/
theorem kernelOperator_single_edge_bound
    (k : (Σ _ : A, I) → (Σ _ : B, J) → ℂ) (edge : I → J → ℂ)
    (p : A → B → I → ℂ) (q : A → B → J → ℂ)
    (hp : ∀ a b i, ‖p a b i‖ = 1) (hq : ∀ a b j, ‖q a b j‖ = 1)
    (hfactor : ∀ a b i j, k ⟨a, i⟩ ⟨b, j⟩ = p a b i * edge i j * q a b j) :
    ‖kernelOperator k‖ ≤
      Real.sqrt ((Fintype.card A : ℝ) * Fintype.card B) * ‖kernelOperator edge‖ := by
  apply kernelOperator_block_schur k _ (norm_nonneg _)
  intro a b
  have heq : (fun i j => k ⟨a, i⟩ ⟨b, j⟩) =
      (fun i j => p a b i * edge i j * q a b j) := by
    funext i j
    exact hfactor a b i j
  rw [heq, kernelOperator_phase_norm edge (p a b) (q a b) (hp a b) (hq a b)]

end FiniteBlockKernel

section FiniteTensorKernel

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [DecidableEq Y] [DecidableEq J]

/-- The tensor product of finite L² spaces, in the coordinate orthonormal bases. -/
def tensorCoordinates (X I : Type*) [Fintype X] [Fintype I] :
    (EuclideanSpace ℂ X ⊗[ℂ] EuclideanSpace ℂ I) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (X × I) :=
  ((EuclideanSpace.basisFun X ℂ).tensorProduct (EuclideanSpace.basisFun I ℂ)).repr

@[simp]
theorem tensorCoordinates_tmul (x : EuclideanSpace ℂ X) (y : EuclideanSpace ℂ I)
    (i : X) (j : I) : tensorCoordinates X I (x ⊗ₜ[ℂ] y) (i, j) = y j * x i := by
  simp [tensorCoordinates]

/-- A product kernel is exactly the tensor product of its two operators,
after identifying tensor coordinates with pairs of indices. -/
theorem kernelOperator_product_intertwines (k : X → Y → ℂ) (l : I → J → ℂ)
    (v : EuclideanSpace ℂ Y ⊗[ℂ] EuclideanSpace ℂ J) :
    kernelOperator (fun (a : X × I) (b : Y × J) => k a.1 b.1 * l a.2 b.2)
        (tensorCoordinates Y J v) =
      tensorCoordinates X I (TensorProduct.mapL (kernelOperator k) (kernelOperator l) v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      ext a
      rcases a with ⟨i, j⟩
      simp [kernelOperator_apply, Fintype.sum_prod_type,
        Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      exact Finset.sum_comm
  | add x y hx hy => simp [map_add, hx, hy]

/-- Exact operator-norm multiplicativity for product kernels on finite boxes. -/
theorem kernelOperator_product_norm (k : X → Y → ℂ) (l : I → J → ℂ) :
    ‖kernelOperator (fun (a : X × I) (b : Y × J) => k a.1 b.1 * l a.2 b.2)‖ =
      ‖kernelOperator k‖ * ‖kernelOperator l‖ := by
  have h := operator_norm_unitary_factors
    (TensorProduct.mapL (kernelOperator k) (kernelOperator l))
    (kernelOperator (fun (a : X × I) (b : Y × J) => k a.1 b.1 * l a.2 b.2))
    (tensorCoordinates X I) (tensorCoordinates Y J).symm
    (fun v => by
      simpa using (kernelOperator_product_intertwines k l ((tensorCoordinates Y J).symm v)))
  exact h.trans (tensor_operator_norm _ _)

end FiniteTensorKernel

end SimplexDensity
