import FunctionFieldBourgain.Inverse
import FunctionFieldBourgain.KLZResults

/-! # Lê–Lott, Bourgain’s L² pointwise ergodic theorem over function fields

Unconditional endpoints. The theorem numbers follow the December draft.
The main result is Theorem 2 of the arXiv HTML. All four conclusions are
in `PaperTheorem`. Constants there are squared. The analytic proof uses
the printed estimates. The linear case of the complete exponential sum
uses `Supplement.repeat_complete`, the same normalized sum at scale 2m.
See `Inverse.lean` for the choice of moment in the cited inverse theorem.
-/
noncomputable section
universe v u
namespace FunctionFieldBourgain.Unconditional
open Polynomial Finset Function MeasureTheory Filter Topology
open scoped ENNReal
variable {F : Type u} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Simultaneous approximation at all exponents coprime to p. -/
theorem corollary_C_2 (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    CorollaryC2 F p :=
  epsilonfree43 (epsilonfree F p)

/-- The three estimates for the circle method, including the linear case. -/
theorem number_theory (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    NumberTheory F p :=
  number_theory_of_C2 (corollary_C_2 F p) (Supplement.gauss_linear (corollary_C_2 F p))

/-- Discrete oscillation inequality. -/
theorem discrete (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    DiscreteTheorem F p :=
  discrete_of_estimates (number_theory F p)

/-- Oscillation, maximal inequality, pointwise convergence and L² convergence
for arbitrary polynomials and commuting measure-preserving actions. -/
theorem theorem_1_2 {ℓ : ℕ} (P : Fin ℓ → Polynomial F[X]) : PaperTheorem.{v} P := by
  let : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  exact paper_of_discrete P (discrete F (ringChar F))

theorem theorem_4_2 {k : ℕ} {r : Fin k → ℕ} (hi : StrictMono r)
    (hr : ∀ i, 0 < r i) (hp : ∀ i, p.Coprime (r i)) (T : Fin k → Action F[X] μ)
    (hc : CommuteActions T) {g : Ω → ℂ} (hg : MemLp g 2 μ) :
    ∀ᵐ x ∂μ, ∃ a : ℂ, Tendsto (fun n =>
      (Fintype.card F:ℂ)⁻¹^n * ∑ f ∈ ball F n,
        g (compose T (List.finRange k) (fun i => f^(r i)) x)) atTop (𝓝 a) :=
  FunctionFieldBourgain.theorem_4_2 hi hr hp T hc hg (llw F p)
    (Supplement.gauss_linear (corollary_C_2 F p))

theorem theorem_5_6 {k : ℕ} (r : Fin k → ℕ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧ ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω)
      [SigmaFinite μ] (T : Fin k → Action F[X] μ), CommuteActions T → ∀ g : Ω → ℂ,
      MemLp g 2 μ → OscBound μ (fun n x =>
        (Fintype.card F:ℂ)⁻¹^n * ∑ f ∈ ball F n,
          g (compose T (List.finRange k) (fun i => f^(r i)) x)) (C * energy μ g) := by
  let : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  exact FunctionFieldBourgain.theorem_5_6 r (llw F (ringChar F))
    (Supplement.gauss_linear (corollary_C_2 F (ringChar F)))

end FunctionFieldBourgain.Unconditional
