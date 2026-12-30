import OddPowers.VMVTBase

/-! The linear and mixed estimates on residue classes, with the
corresponding reduction of scale inside a single class. -/
noncomputable section
open Finset
namespace OddPowers.VMVT


def Mixed (p d l H b : ℕ) (L : ℝ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (t : ℕ → ℕ) (w : Ω → ℝ) (f : ℕ → Ω → ℂ)
    (A B : Finset ℕ) (μ : ℕ → ℝ) (E : ℝ), (∀ x, 0 ≤ w x) → (∀ i, 0 ≤ μ i) →
    0 ≤ E → Rich p d H t w f (A ∪ B) → Blocks p d H t w f (A ∪ B) μ E →
    Ball p 1 t A → Ball p b t B → Apart p t A B →
    mix d l w f A B ≤ L * E * mass μ A ^ tri l * mass μ B ^ (tri d - tri l)

def Rescale (p d : ℕ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] {t : ℕ → ℕ} {w : Ω → ℝ} {f : ℕ → Ω → ℂ}
    {S : Finset ℕ} {μ : ℕ → ℝ} {E : ℝ} {H a : ℕ},
    0 < a → a ≤ H → Rich p d H t w f S → Blocks p d H t w f S μ E → Ball p a t S →
    ∃ t', Rich p d (H-a) t' w f S ∧ Blocks p d (H-a) t' w f S μ E

variable {Ω : Type} [Fintype Ω] {t : ℕ → ℕ} {w : Ω → ℝ} {f : ℕ → Ω → ℂ}
  {S T A B : Finset ℕ} {μ : ℕ → ℝ} {p d k l n m a b h H : ℕ} {E L : ℝ}

lemma Blocks.mono (h : Blocks p d H t w f S μ E) (hT : T ⊆ S) :
    Blocks p d H t w f T μ E :=
  fun U hu => h U (Subset.trans hu hT)

end OddPowers.VMVT
end

