import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Progressions.Earlier.Operators
import Progressions.Earlier.Regularity

/-!
# Kernel estimates from exact Gram identities

The squared Cauchy--Schwarz estimate is proved for finite probability weights.
Analytic bounds for the displayed scalar Gram energies and the other-coordinate
moments remain explicit inputs.  No partition approximation is assumed silently.
-/

namespace PrimeLattice

open scoped BigOperators

noncomputable section

variable {A R : Type*} [Fintype A] [Fintype R]

/-- Weighted finite Cauchy--Schwarz, without a normalization requirement. -/
theorem weighted_cauchy_schwarz (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (f g : A → ℝ) :
    (∑ a, w a * f a * g a) ^ 2 ≤
      (∑ a, w a * (f a) ^ 2) * (∑ a, w a * (g a) ^ 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro a ha
    exact mul_nonneg (hw a) (sq_nonneg _)
  · intro a ha
    exact mul_nonneg (hw a) (sq_nonneg _)
  · intro a ha
    ring_nf
    exact le_rfl

/-- The fourth Schatten power, written purely as its finite Gram sum. -/
def kernelGramEnergy (μ : A → ℝ) (w : R → ℝ) (F : A → R → ℝ) : ℝ :=
  ∑ r, ∑ s, w r * w s * (weightedGram μ F r s) ^ 2

section Tensor

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : I → Type*} [∀ i, Fintype (X i)]

/-- Squared form of the joint estimate (27)--(28).

Only the L² moment of the product of the other scalar Gram kernels is used.
It is a fixed deduplicated sieve moment, with two independent rooted bases
for each other coordinate. This avoids invoking a separate higher-order
Hölder theorem while using the same total moment complexity.
-/
theorem tensor_gram_cauchy_schwarz (μ : ∀ i, X i → ℝ)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (F : ∀ i, X i → R → ℝ) (i : I) :
    (∑ x, productWeight μ x * (tensorKernel w F x) ^ 2) ^ 2 ≤
      kernelGramEnergy (μ i) w (F i) *
        (∑ r, ∑ s, w r * w s *
          (∏ j ∈ Finset.univ.erase i, weightedGram (μ j) (F j) r s) ^ 2) := by
  classical
  rw [tensorGram_sq]
  have h := weighted_cauchy_schwarz
    (fun p : R × R ↦ w p.1 * w p.2)
    (fun p ↦ mul_nonneg (hw p.1) (hw p.2))
    (fun p ↦ weightedGram (μ i) (F i) p.1 p.2)
    (fun p ↦ ∏ j ∈ Finset.univ.erase i, weightedGram (μ j) (F j) p.1 p.2)
  have hprod (r s : R) : weightedGram (μ i) (F i) r s *
      (∏ j ∈ Finset.univ.erase i, weightedGram (μ j) (F j) r s) =
      ∏ j, weightedGram (μ j) (F j) r s :=
    Finset.mul_prod_erase Finset.univ (fun j ↦ weightedGram (μ j) (F j) r s)
      (Finset.mem_univ i)
  simp only [Fintype.sum_prod_type] at h
  simpa only [kernelGramEnergy, mul_assoc, hprod] using h

/-- Quantitative joint-kernel approximation from a small scalar Gram energy
and the fixed other-coordinate sieve moment. -/
theorem tensor_kernel_energy_bound (μ : ∀ i, X i → ℝ)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (F : ∀ i, X i → R → ℝ) (i : I)
    (ε L : ℝ) (hL : 0 ≤ L)
    (hsmall : kernelGramEnergy (μ i) w (F i) ≤ ε ^ 4)
    (hmoment : (∑ r, ∑ s, w r * w s *
      (∏ j ∈ Finset.univ.erase i, weightedGram (μ j) (F j) r s) ^ 2) ≤ L ^ 2) :
    (∑ x, productWeight μ x * (tensorKernel w F x) ^ 2) ≤ ε ^ 2 * L := by
  have hcs := tensor_gram_cauchy_schwarz μ w hw F i
  have hsmall0 : 0 ≤ kernelGramEnergy (μ i) w (F i) := by
    apply Finset.sum_nonneg
    intro r hr
    apply Finset.sum_nonneg
    intro s hs
    exact mul_nonneg (mul_nonneg (hw r) (hw s)) (sq_nonneg _)
  have hmoment0 : 0 ≤ (∑ r, ∑ s, w r * w s *
      (∏ j ∈ Finset.univ.erase i, weightedGram (μ j) (F j) r s) ^ 2) := by
    apply Finset.sum_nonneg
    intro r hr
    apply Finset.sum_nonneg
    intro s hs
    exact mul_nonneg (mul_nonneg (hw r) (hw s)) (sq_nonneg _)
  have hproduct := mul_le_mul hsmall hmoment hmoment0 (by positivity : 0 ≤ ε ^ 4)
  have hsq := hcs.trans hproduct
  have htarget : 0 ≤ ε ^ 2 * L := mul_nonneg (sq_nonneg ε) hL
  apply le_of_sq_le_sq _ htarget
  nlinarith only [hsq]

end Tensor

section FiniteModes

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J]

/-- Approximation of actual finite-rank mode sums by an orthogonal projection. -/
theorem finite_mode_projection_bound (U : Submodule ℝ H) [U.HasOrthogonalProjection]
    (v : J → H) (c : J → ℝ) (ε : ℝ)
    (hsmall : ∀ j, ‖v j - U.starProjection (v j)‖ ≤ ε) :
    ‖(∑ j, c j • v j) - U.starProjection (∑ j, c j • v j)‖ ≤
      ε * ∑ j, |c j| := by
  classical
  have heq : (∑ j, c j • v j) - U.starProjection (∑ j, c j • v j) =
      ∑ j, c j • (v j - U.starProjection (v j)) := by
    simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  rw [heq]
  calc
    ‖∑ j, c j • (v j - U.starProjection (v j))‖ ≤
        ∑ j, ‖c j • (v j - U.starProjection (v j))‖ := norm_sum_le _ _
    _ = ∑ j, |c j| * ‖v j - U.starProjection (v j)‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, |c j| * ε := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hsmall j) (abs_nonneg _)
    _ = ε * ∑ j, |c j| := by rw [← Finset.sum_mul]; ring

/-- The elementary rank factor in the retained Hilbert--Schmidt estimate. -/
theorem sum_abs_sq_le_card_mul_sum_sq (c : J → ℝ) :
    (∑ j, |c j|) ^ 2 ≤ (Fintype.card J : ℝ) * ∑ j, (c j) ^ 2 := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |c j|) (fun _ ↦ (1 : ℝ))
  simpa only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, mul_comm] using h

/-- Weighted Hilbert--Schmidt energy of a finite family of operator columns. -/
def columnEnergy (w : R → ℝ) (v : R → H) : ℝ := ∑ r, w r * ‖v r‖ ^ 2

/-- Weighted fourth Gram energy of actual Hilbert-space columns. -/
def columnGramEnergy (w : R → ℝ) (v : R → H) : ℝ :=
  ∑ r, ∑ s, w r * w s * (inner ℝ (v r) (v s)) ^ 2

/-- The elementary inequality S₄ ≤ S₂, expressed without introducing
an unverified Schatten-norm interface. -/
theorem columnGramEnergy_le_columnEnergy_sq (w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (v : R → H) : columnGramEnergy w v ≤ (columnEnergy w v) ^ 2 := by
  classical
  unfold columnGramEnergy columnEnergy
  calc
    (∑ r, ∑ s, w r * w s * (inner ℝ (v r) (v s)) ^ 2) ≤
        ∑ r, ∑ s, w r * w s * (‖v r‖ ^ 2 * ‖v s‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro r hr
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw r) (hw s))
      have h := pow_le_pow_left₀ (abs_nonneg (inner ℝ (v r) (v s)))
        (abs_real_inner_le_norm (v r) (v s)) 2
      simpa only [sq_abs, mul_pow] using h
    _ = (∑ r, w r * ‖v r‖ ^ 2) ^ 2 := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      ring

/-- Finite-mode scalar quantization controls the retained operator's
Hilbert--Schmidt energy with a dimension-independent root-space bound. -/
theorem finite_mode_columnEnergy_bound (U : Submodule ℝ H) [U.HasOrthogonalProjection]
    (v : J → H) (c : J → R → ℝ) (w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (ε : ℝ) (hsmall : ∀ j, ‖v j - U.starProjection (v j)‖ ≤ ε) :
    columnEnergy w (fun r ↦ (∑ j, c j r • v j) -
      U.starProjection (∑ j, c j r • v j)) ≤
      ε ^ 2 * (Fintype.card J : ℝ) * (∑ r, w r * ∑ j, (c j r) ^ 2) := by
  classical
  have hp (r : R) : ‖(∑ j, c j r • v j) -
      U.starProjection (∑ j, c j r • v j)‖ ^ 2 ≤
        ε ^ 2 * (Fintype.card J : ℝ) * ∑ j, (c j r) ^ 2 := by
    have h := finite_mode_projection_bound U v (fun j ↦ c j r) ε hsmall
    calc
      _ ≤ (ε * ∑ j, |c j r|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ε ^ 2 * (∑ j, |c j r|) ^ 2 := mul_pow ..
      _ ≤ ε ^ 2 * ((Fintype.card J : ℝ) * ∑ j, (c j r) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_abs_sq_le_card_mul_sum_sq (fun j ↦ c j r))
          (sq_nonneg ε)
      _ = _ := by ring
  unfold columnEnergy
  calc
    _ ≤ ∑ r, w r * (ε ^ 2 * (Fintype.card J : ℝ) * ∑ j, (c j r) ^ 2) :=
      Finset.sum_le_sum (fun r hr ↦ mul_le_mul_of_nonneg_left (hp r) (hw r))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring

/-- The retained finite-rank part is approximated in fourth Gram energy. -/
theorem finite_mode_gram_bound (U : Submodule ℝ H) [U.HasOrthogonalProjection]
    (v : J → H) (c : J → R → ℝ) (w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (ε : ℝ) (hsmall : ∀ j, ‖v j - U.starProjection (v j)‖ ≤ ε) :
    columnGramEnergy w (fun r ↦ (∑ j, c j r • v j) -
      U.starProjection (∑ j, c j r • v j)) ≤
      (ε ^ 2 * (Fintype.card J : ℝ) * (∑ r, w r * ∑ j, (c j r) ^ 2)) ^ 2 := by
  apply (columnGramEnergy_le_columnEnergy_sq w hw _).trans
  apply pow_le_pow_left₀ _ (finite_mode_columnEnergy_bound U v c w hw ε hsmall) 2
  exact Finset.sum_nonneg (fun r hr ↦ mul_nonneg (hw r) (sq_nonneg _))

end FiniteModes

end

end PrimeLattice
