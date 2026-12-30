import FunctionFieldBourgain.Gauss

/-! The printed chain of implications. For systems with a linear
exponent the Gauss input is kept visible here. See LinearGauss.lean
for a separate supplement. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function MeasureTheory
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {p : ℕ}

def CorollaryC2 (F : Type*) [Field F] [Fintype F] (p : ℕ) :=
  ∀ (κ : Type) [Fintype κ] (r : κ → ℕ), Injective r → (∀ i, 0 < r i) →
    (∀ i, p.Coprime (r i)) → Simultaneous F r

def GaussWithLinear (F : Type*) [Field F] [Fintype F] (p : ℕ) :=
  ∀ (κ : Type) [Fintype κ] (r : κ → ℕ), Injective r → (∀ i, 0 < r i) →
    (∀ i, p.Coprime (r i)) → (∃ i, r i = 1) →
    ∃ B z : ℝ≥0∞, B ≠ ∞ ∧ z < 1 ∧ GaussDecay F r B z

theorem number_theory_of_C2 (h : CorollaryC2 F p) (hl : GaussWithLinear F p) :
    NumberTheory F p := by
  intro κ _ r hi hr hp
  have hs := h _ _ hi hr hp
  obtain ⟨E,u,hE,hu,hm⟩ := minorarcestimate hi hr hs
  obtain ⟨A,t,hA,ht,ho⟩ := oscillatory_decay hr hs
  have hh : ∃ B z : ℝ≥0∞, B ≠ ∞ ∧ z < 1 ∧ GaussDecay F r B z := by
    by_cases h₁ : ∃ i, r i = 1
    · exact hl _ r hi hr hp h₁
    · push Not at h₁
      exact GaussSumBound (fun i => by have := hr i; have := h₁ i; omega) hs
  obtain ⟨B,z,hB,hz,hg⟩ := hh
  exact ⟨E,u,A,t,B,z,hE,hu,hA,ht,hB,hz,hm,ho,hg⟩

theorem main_printed [Fact p.Prime] [CharP F p] (P : ι → Polynomial F[X])
    (Ω : Type*) [MeasurableSpace Ω] (h : CorollaryC2 F p) (hl : GaussWithLinear F p) :
    MainTheorem P Ω := main_of_estimates _ _ (number_theory_of_C2 h hl)

end FunctionFieldBourgain
