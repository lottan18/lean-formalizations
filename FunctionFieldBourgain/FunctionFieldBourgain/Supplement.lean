import FunctionFieldBourgain.Results
import FunctionFieldBourgain.LinearGauss

/-! Results that use the separate linear Gauss supplement. -/
noncomputable section
universe v u
namespace FunctionFieldBourgain.Supplement
open Polynomial MeasureTheory
variable {F : Type u} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]

theorem linear_from_LLW (hl : LLW F p) : GaussWithLinear F p :=
  gauss_linear (epsilonfree43 (epsilonfree31 hl))

theorem discrete_from_LLW (hl : LLW F p) : DiscreteTheorem F p :=
  discrete_printed hl (linear_from_LLW hl)

theorem theorem_1_2 {ℓ : ℕ} (P : Fin ℓ → Polynomial F[X]) (hl : LLW F p) :
    PaperTheorem.{v} P :=
  FunctionFieldBourgain.theorem_1_2 P hl (linear_from_LLW hl)

end FunctionFieldBourgain.Supplement
