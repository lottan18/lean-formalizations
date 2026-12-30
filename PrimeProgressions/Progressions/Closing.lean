import Progressions.Transference
open Filter
noncomputable section
namespace Progressions
open Progressions.Dual Progressions.Model

/-- Box estimates required at a fixed accuracy. The direction family may
depend on the cutoff. Its length s and the fourth moment bound C are fixed. -/
def AtScale {d k : ℕ} (P : Family d k) (W M Y N s K : ℕ) [NeZero N]
    (nu : Box d N → ℝ) (C θ τ η : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (q : A → Fin s → Box d N),
    Orthogonal nu (tests M q) K η ∧ Doubled M q nu η ∧ Fourth M q nu C ∧
      VonNeumann P W M Y q nu θ τ

def BoxInput {d k : ℕ} (P : Family d k) (H : Finset ℕ) (a ε : ℝ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∃ u : ℝ, 0 < u ∧ u < ε/2 ∧ ∃ χ, Cutoff χ ∧
    ∃ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ →
    ∃ θ : ℝ, 0 < θ ∧ ∀ K : ℕ, ∀ η : ℝ, 0 < η →
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero (size a X)], ∀ b ∈ residues d H (modulus a X),
    AtScale P (modulus a X) (stepLimit L (size a X))
      (stepLimit (2*L) (size a X)) (size a X) s K
      (majorant H χ (modulus a X) u b) C θ τ η

theorem transfer_of_boxes {d k : ℕ} {P : Family d k} {H : Finset ℕ} {a ε : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hb : BoxInput P H a ε) :
    TransferInput P H a ε := by
  obtain ⟨L,hL,u,hu,hu',χ,hχ,s,C,hC,h⟩ := hb
  refine ⟨2*L,by positivity,u,hu,hu',χ,hχ,?_⟩
  intro τ ht
  obtain ⟨θ,hθ,hθ'⟩ := h (τ / (k+1)) (by positivity)
  obtain ⟨K,η,hη,hres⟩ := tolerances s hC ht hθ
  filter_upwards [hθ' K η hη,(size_large ha ha').eventually (eventually_gt_atTop 1),
    (limits_grow ha ha' hL).eventually (eventually_gt_atTop 0)] with X hX hN hM
  intro inst b hbr
  let _ : NeZero (stepLimit L (size a X)) := ⟨hM.ne'⟩
  obtain ⟨A,hA,hnA,q,ho,hd,hf,hv⟩ := hX b hbr
  exact hres _ _ _ _ _ _ P q _ (majorant_nonneg (primorial_pos _) hN hu b) ho hd hf hv

def Lattice.BoxEstimates : Prop :=
  ∀ d : ℕ, 0 < d → ∀ k : ℕ, ∀ Q : Family d k,
    Vanishes Q → generalPosition Q → Function.Injective Q → BoxInput Q {0} (1/10) (1/2)

def Twins.BoxEstimates : Prop :=
  ∀ H : Finset ℕ, Twins.Admissible H → ∀ ε : ℝ, 0 < ε →
  ∀ k : ℕ, ∀ Q : Family 1 k, Vanishes Q → Function.Injective Q → BoxInput Q H 1 ε

theorem Lattice.theorem_1_of_box_estimates (hg : GridInput) (hs : Lattice.BoxEstimates) : latticeTheorem :=
  lattice_of_grid_and_sieve hg (fun d hd k Q hq hp hi =>
    transfer_of_boxes (by norm_num) (by norm_num) (hs d hd k Q hq hp hi))

theorem Twins.theorem_1 (hg : GridInput) (hs : Twins.BoxEstimates) : Twins.twinTheorem :=
  twins_of_grid_and_sieve hg (fun H ha ε he k Q hq hi =>
    transfer_of_boxes zero_lt_one le_rfl (hs H ha ε he k Q hq hi))

theorem Twins.gap (hg : GridInput) (hs : Twins.BoxEstimates) (hp : Twins.PolymathInput) :
    Twins.GapConclusion := Twins.corollary_1_2 hp (Twins.theorem_1 hg hs)

end Progressions
