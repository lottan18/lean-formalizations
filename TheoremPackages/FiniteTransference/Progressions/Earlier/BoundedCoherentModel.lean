import Progressions.Earlier.ScalarInputs

/-!
# Uniform coherent models with a fixed cap

The product length and accuracy are chosen before the ambient finite space and
the entire test family. The cap B is inherited from the original majorant
bound and does not grow with the number of colors. The product estimates are
explicit hypotheses; this file does not assert their analytic provenance.
-/

open scoped BigOperators
open Finset Set

namespace PrimeLattice.Coherent

universe u v

variable {C : Type*} [Fintype C]

/-- Fixed-product orthogonality produces cap-B models, uniformly in the space. -/
theorem exists_bounded_model_accuracy (B M ε : ℝ)
    (hB : 0 < B) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ {X : Type u} [Fintype X] {U : Type v}
        (w ν : X → ℝ) (test : U → X → ℝ) (p : X × C → ℝ),
        (∀ x, 0 ≤ w x) → (∀ x, 0 ≤ ν x) →
        (∑ x, w x * (ν x + 1)) ≤ M → (∀ t x, |test t x| ≤ 1) →
        (∀ j, 0 ≤ p j) → (∀ x, ∑ c, p (x, c) ≤ B * ν x) →
        (∀ raw : List U, raw.length ≤ K →
          |scalarCorrelation w ν (productTest test raw)| ≤ τ) →
        ∃ g : X × C → ℝ,
          (∀ j, 0 ≤ g j) ∧ (∀ x, ∑ c, g (x, c) ≤ B) ∧
          ∀ c t, |(∑ x, w x * p (x, c) * test t x) -
            ∑ x, w x * g (x, c) * test t x| ≤ ε := by
  classical
  have heB : 0 < ε / B := div_pos hε hB
  obtain ⟨K, τ, hτ, hcontrol⟩ := exists_product_accuracy (C := C) M (ε / B) hM heB
  refine ⟨K, τ, hτ, ?_⟩
  intro X _ U w ν test p hw hν hmass htest hp hmajor hproducts
  let p' : X × C → ℝ := fun j => p j / B
  have hp' : ∀ j, 0 ≤ p' j := fun j => div_nonneg (hp j) hB.le
  have hmajor' : ∀ x, ∑ c, p' (x, c) ≤ ν x := by
    intro x
    simp only [p', ← Finset.sum_div]
    exact (div_le_iff₀ hB).mpr (by simpa [mul_comm] using hmajor x)
  have hmodel : ∃ h ∈ (simplex : Set (X × C → ℝ)),
      ∀ c t, |(∑ x, w x * p' (x, c) * test t x) -
        ∑ x, w x * h (x, c) * test t x| ≤ ε / B := by
    apply exists_model_of_finite_models w test
      (fun j : C × U => ∑ x, w x * p' (x, j.1) * test j.2 x) (ε / B)
    intro s
    have hsproducts : ∀ raw : List s, raw.length ≤ K →
        |scalarCorrelation w ν (productTest (fun t : s => test t) raw)| ≤ τ := by
      intro raw hlen
      have hh := hproducts (raw.map Subtype.val) (by simpa using hlen)
      have heq : productTest test (raw.map Subtype.val) =
          productTest (fun t : s => test t) raw := by
        funext x
        simp only [productTest, List.map_map, Function.comp_def]
      rwa [heq] at hh
    obtain ⟨h, hh, hm⟩ := exists_coherent_model_of_max_correlation w ν
      (fun t : s => test t) p' (ε / B) heB.le hw hp' hmajor'
      (hcontrol w ν (fun t : s => test t) hw hν hmass (fun t => htest t) hsproducts)
    refine ⟨h, hh, ?_⟩
    intro c t ht
    exact hm (c, ⟨t, ht⟩)
  obtain ⟨h, hh, hm⟩ := hmodel
  refine ⟨fun j => B * h j, (fun j => mul_nonneg hB.le (hh.1 j)), ?_, ?_⟩
  · intro x
    rw [← Finset.mul_sum]
    simpa using mul_le_mul_of_nonneg_left (hh.2 x) hB.le
  · intro c t
    have heq : (∑ x, w x * p (x, c) * test t x) -
        (∑ x, w x * (B * h (x, c)) * test t x) =
        B * ((∑ x, w x * p' (x, c) * test t x) -
          ∑ x, w x * h (x, c) * test t x) := by
      simp only [mul_sub, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro x _
      · dsimp [p']
        field_simp
      · ring
    rw [heq, abs_mul, abs_of_pos hB]
    calc
      _ ≤ B * (ε / B) := mul_le_mul_of_nonneg_left (hm c t) hB.le
      _ = ε := mul_div_cancel₀ _ (ne_of_gt hB)

omit [Fintype C] in
/-- The constant-one test gives actual color means with the same error. -/
theorem color_means_of_constant_test {X U : Type*} [Fintype X]
    (w : X → ℝ) (test : U → X → ℝ) (p g : X × C → ℝ)
    (ε : ℝ) (t₀ : U) (hone : ∀ x, test t₀ x = 1)
    (hcorr : ∀ c t, |(∑ x, w x * p (x, c) * test t x) -
      ∑ x, w x * g (x, c) * test t x| ≤ ε) :
    ∀ c, |(∑ x, w x * p (x, c)) - ∑ x, w x * g (x, c)| ≤ ε := by
  intro c
  simpa only [hone, mul_one] using hcorr c t₀

end PrimeLattice.Coherent
