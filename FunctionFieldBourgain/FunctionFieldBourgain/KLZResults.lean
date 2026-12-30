import FunctionFieldBourgain.LLWResults
import FunctionFieldBourgain.KLZSmall

/-! # The published mean value theorem as explicit hypothesis -/
noncomputable section
universe v u
namespace FunctionFieldBourgain
open Polynomial LLWProof
variable {F : Type u} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]

theorem theorem_1_2_of_KLZ {ℓ : ℕ} (P : Fin ℓ → Polynomial F[X])
    (H : KLZ F p) (G : GaussWithLinear F p) : PaperTheorem.{v} P :=
  theorem_1_2_of_mean_value P (mean_of_KLZ H) G

namespace Supplement

theorem discrete_from_KLZ (H : KLZ F p) : DiscreteTheorem F p :=
  discrete_from_mean_value (mean_of_KLZ H)

theorem theorem_1_2_of_KLZ {ℓ : ℕ} (P : Fin ℓ → Polynomial F[X])
    (H : KLZ F p) : PaperTheorem.{v} P :=
  theorem_1_2_of_mean_value P (mean_of_KLZ H)

end Supplement
end FunctionFieldBourgain
