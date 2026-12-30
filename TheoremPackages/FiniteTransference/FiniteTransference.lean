import Progressions.DenseModel
import Progressions.BoundedNarrow

/-! # Dense model, Gowers–Cauchy–Schwarz and concatenation -/

open Finset Filter
noncomputable section
namespace Progressions.Named

/-! ## Finite transference -/

/-- The dense model theorem on an arbitrary nonempty finite space with uniform measure.
The orthogonality hypothesis includes the empty product. The constants K and η depend
only on ε. We transport the box version along a bijection. -/
theorem dense_model {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ (α : Type*) [Fintype α] [Nonempty α],
    ∀ F : Set (α → ℝ), (∀ u ∈ F, ∀ x, |u x| ≤ 1) →
    ∀ ν : α → ℝ, (∀ j : ℕ, j ≤ K → ∀ U : Fin j → α → ℝ, (∀ i, U i ∈ F) →
      |(∑ x, (ν x - 1) * ∏ i, U i x) / Fintype.card α| ≤ η) →
    ∀ f : α → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
      ∃ g : α → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
        ∀ u ∈ F, |(∑ x, (f x - g x) * u x) / Fintype.card α| ≤ ε := by
  classical
  obtain ⟨K,η,hη,h⟩ := Model.theorem_D hε
  refine ⟨K,η,hη,?_⟩
  intro α _ _ F hF ν hν f hf
  let n := Fintype.card α
  let : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : Box 1 n ≃ α := Fintype.equivOfCardEq (by simp [Box,ZMod.card,n])
  let G := (fun u : α → ℝ => u ∘ e) '' F
  have hG : ∀ u ∈ G, ∀ x, |u x| ≤ 1 := by
    rintro _ ⟨u,hu,rfl⟩ x
    exact hF u hu (e x)
  have ho : Model.Orthogonal (ν ∘ e) G K η := by
    intro j hj U hU
    choose V hV he using hU
    have eq : U = fun i => V i ∘ e := funext fun i => (he i).symm
    rw [eq]
    unfold Model.bias Model.corr mass
    simp only [pow_one,Function.comp_apply]
    rw [e.sum_comp (fun x => (ν x - 1) * ∏ i, V i x)]
    exact hν j hj V hV
  obtain ⟨g,hg,hg'⟩ := h 1 n G hG _ ho (f ∘ e) (fun x => hf (e x))
  refine ⟨g ∘ e.symm,fun x => hg (e.symm x),fun u hu => ?_⟩
  rw [← e.sum_comp (fun x => (f x - (g ∘ e.symm) x) * u x)]
  simpa [Function.comp_def,Model.corr,mass] using hg' (u ∘ e) ⟨u,hu,rfl⟩

/-- Gowers–Cauchy–Schwarz for the local cube with a common translation in a finite
abelian group and two independent samples per coordinate. -/
theorem gowers_cauchy_schwarz {I J G : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype G] [AddCommGroup G] (D : (I → J) → G) (F : (I → Bool) → G → ℝ) :
    |GCS.cube D F| ^ Fintype.card (I → Bool) ≤ ∏ v, |GCS.cube D (fun _ => F v)| :=
  GCS.gcs D F

/-- Bounded multiaffine case of concatenation used in the prime lattice proof,
following Kravitz–Kuca–Leng. The repetition count precedes the accuracy. -/
theorem bounded_concatenation (d m s : ℕ) (hd : 0 < d) (hm : 0 < m) (hs : 0 < s) :
    ∃ t : ℕ, 0 < t ∧ ∀ a : ℝ, 0 < a → ∃ κ : ℝ, 0 < κ ∧
    ∀ᶠ H : ℕ in atTop, ∀ M N V : ℕ, ∀ [NeZero N], H^(2*m+1) ≤ M →
    ∀ (Q : Reference.Slopes s d) (μ : Fin s → PET.Mon),
      Reference.Eligible m V Q → Reference.Selection Q μ →
      Repair.Concatenation M H (Reference.variableBox N H m Q) (Reference.fixedBox N t Q μ) a κ :=
  BoundedSplit.narrow d m s hd hm hs


end Progressions.Named
end

namespace FiniteTransference

alias dense_model := Progressions.Named.dense_model
alias gowers_cauchy_schwarz := Progressions.Named.gowers_cauchy_schwarz
alias bounded_concatenation := Progressions.Named.bounded_concatenation

end FiniteTransference
