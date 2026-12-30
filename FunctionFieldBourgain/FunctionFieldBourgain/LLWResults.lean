import FunctionFieldBourgain.Supplement
import FunctionFieldBourgain.LLWPartition

/-! # Endpoints after proving Lê–Liu–Wooley Theorem 3.1 from their Theorem 2.5 -/
noncomputable section
universe v u
namespace FunctionFieldBourgain
open Polynomial LLWProof
variable {F : Type u} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]

theorem theorem_1_2_of_mean_value {ℓ : ℕ} (P : Fin ℓ → Polynomial F[X])
    (V : MeanValue F p) (G : GaussWithLinear F p) : PaperTheorem.{v} P :=
  theorem_1_2 P (llw_of_mean_value V) G

namespace Supplement

theorem discrete_from_mean_value (V : MeanValue F p) : DiscreteTheorem F p :=
  discrete_from_LLW (llw_of_mean_value V)

theorem theorem_1_2_of_mean_value {ℓ : ℕ} (P : Fin ℓ → Polynomial F[X])
    (V : MeanValue F p) : PaperTheorem.{v} P :=
  theorem_1_2 P (llw_of_mean_value V)

end Supplement
end FunctionFieldBourgain
