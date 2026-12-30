import Progressions.Orthogonality
import Progressions.Closing

/-! The polynomial forms estimates on the concrete vertex systems used
in §4 imply all three moment conditions in AtScale. -/
open Finset Filter
noncomputable section
namespace Progressions
open Progressions.Dual Axis Forms

def cubeTests {s d N : ℕ} [NeZero N] {A : Type} [Fintype A] (M : ℕ)
    (q : A → Fin s → Box d N) (nu : Box d N → ℝ) (K : ℕ) (γ : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ K →
    Uniform (groupShift (I:=I) (allShifts M q)) nu γ

def fourthCost (s : ℕ) : ℝ := 2^Fintype.card (Fin 4 → V s) * 2

theorem cube_tolerance (s K : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 2^Fintype.card (Bool → V s)*γ ≤ η ∧
      ∀ j ≤ K, γ ≤ slack s (Fin (j+1)) η := by
  let f (j : ℕ) := slack s (Fin (j+1)) η
  obtain ⟨m,_,hm⟩ := exists_min_image (range (K+1)) f (nonempty_range_iff.mpr (by omega))
  let B := (2:ℝ)^Fintype.card (Bool → V s)
  have hb : 0 < B := by unfold B; positivity
  have hf : 0 < f m := by unfold f slack; positivity
  refine ⟨min 1 (min (η/B) (f m)),by positivity,min_le_left _ _,?_,?_⟩
  · change B * _ ≤ _
    rw [mul_comm,← le_div_iff₀ hb]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · intro j hj
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (hm j (mem_range.mpr (Nat.lt_succ_of_le hj))))

theorem moment_conditions (s K : ℕ) [NeZero s] {η : ℝ} (he : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ d N M : ℕ, ∀ [NeZero N] [NeZero M],
      ∀ {A : Type} [Fintype A] [Nonempty A], ∀ (q : A → Fin s → Box d N) (nu : Box d N → ℝ),
      (∀ x, 0 ≤ nu x) → cubeTests M q nu (K+4) γ →
      Model.Orthogonal nu (tests M q) K η ∧ Doubled M q nu η ∧ Fourth M q nu (fourthCost s) := by
  obtain ⟨γ,hγ,hu,hd,hk⟩ := cube_tolerance s K he
  refine ⟨γ,hγ,?_⟩
  intro d N M hN hM A hA hA' q nu hn ht
  refine ⟨orthogonality q he ?_,?_,?_⟩
  · intro j hj S
    exact (ht (Fin (j+1)) (by rw [Fintype.card_fin];omega) S).trans (hk j hj)
  · exact le_trans (double_of_uniform q (ht Bool (by simp))) hd
  · intro v _
    exact majorant_fourth v hn hu (ht (Fin 4) (by simp))


/-- One fixed accuracy, one order of products. This finite consequence
does not claim uniformity of the step exponent as the accuracy varies. -/
theorem models_of_forms (s : ℕ) [NeZero s] {θ τ : ℝ} (ht : 0 < τ) (hθ : 0 < θ) :
    ∃ K : ℕ, ∃ γ : ℝ, 0 < γ ∧
    ∀ d k W N M : ℕ, ∀ [NeZero N] [NeZero M], ∀ {A : Type} [Fintype A] [Nonempty A],
    ∀ (P : Family d k) (q : A → Fin s → Box d N) (nu : Box d N → ℝ),
    (∀ x, 0 ≤ nu x) → cubeTests M q nu K γ →
    VonNeumann P W M M q nu θ (τ / (k+1)) → Models P W M N nu τ := by
  obtain ⟨K,η,hη,hres⟩ := tolerances s (by unfold fourthCost;positivity : 0 ≤ fourthCost s) ht hθ
  obtain ⟨γ,hγ,hc⟩ := moment_conditions s K hη
  refine ⟨K+4,γ,hγ,?_⟩
  intro d k W N M hN hM A hA hA' P q nu hn hforms hv
  obtain ⟨ho,hd,hf⟩ := hc _ _ _ q nu hn hforms
  exact hres d k W N M M P q nu hn ho hd hf hv

end Progressions
