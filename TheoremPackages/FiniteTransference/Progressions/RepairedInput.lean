import Progressions.Repair

/-! The order in which the parameters are chosen. Take L=h².
The two forms conditions now involve at most four original boxes, or one
original and one fixed box. Neither order depends on accuracy. -/
open Filter
noncomputable section
namespace Progressions.Repair
open Progressions.Dual Forms

theorem short_ratio (r B : ℕ) {γ : ℝ} (hg : 0 < γ) :
    ∀ᶠ H : ℕ in atTop, 12*r*B*(H.sqrt:ℝ)/H ≤ γ := by
  let m := ⌈12*r*B/γ⌉₊
  filter_upwards [eventually_ge_atTop (m*m),eventually_gt_atTop 0] with H hh hp
  have hu : 12*r*B/γ ≤ (H.sqrt:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_sqrt.mpr hh))
  rw [div_le_iff₀ (by positivity),mul_comm γ]
  exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).mp hu) (Nat.cast_nonneg _)).trans
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sqrt_le H) hg.le)

def atCutoff {d k : ℕ} (P : Family d k) (W M Y N H s r : ℕ) [NeZero N]
    (nu : Box d N → ℝ) (θ τ a κ γ : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (q : A → Fin s → Box d N)
    (b : Fin r → Box d N), Concatenation M H q b a κ ∧
      Uniform (mixedShift M H.sqrt q b) nu γ ∧ cubeTests M q nu 4 γ ∧
      VonNeumann P W M Y q nu θ τ

def Input {d k : ℕ} (P : Family d k) (T : Finset ℕ) (w ε : ℝ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ ∃ u : ℝ, 0 < u ∧ u < ε/2 ∧ ∃ χ, Cutoff χ ∧
    ∃ s r : ℕ, 0 < s ∧ ∀ τ : ℝ, 0 < τ → ∃ θ : ℝ, 0 < θ ∧
    ∀ a : ℝ, 0 < a → ∃ κ : ℝ, 0 < κ ∧ ∀ γ : ℝ, 0 < γ →
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero (size w X)], ∀ b ∈ residues d T (modulus w X),
    atCutoff P (modulus w X) (stepLimit (h^2) (size w X))
      (stepLimit (2*h^2) (size w X)) (size w X) (stepLimit h (size w X))
      s r (majorant T χ (modulus w X) u b) θ τ a κ γ

theorem boxes {d k : ℕ} {P : Family d k} {T : Finset ℕ} {w ε : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1) (hi : Input P T w ε) : BoxInput P T w ε := by
  obtain ⟨h,hh,u,hu,hu',χ,hχ,s,r,hs,hhτ⟩ := hi
  let _ : NeZero s := ⟨hs.ne'⟩
  refine ⟨h^2,by positivity,u,hu,hu',χ,hχ,s,fourthCost s,by unfold fourthCost; positivity,?_⟩
  intro τ ht
  obtain ⟨θ,hθ,hθ'⟩ := hhτ τ ht
  refine ⟨θ,hθ,?_⟩
  intro J η hη
  obtain ⟨a,ha,hrep⟩ := proposition_4_1 s r J hη
  obtain ⟨κ,hκ,hcut⟩ := hθ' a ha
  obtain ⟨B,γ,hγ,hr⟩ := hrep κ hκ
  obtain ⟨δ,hδ,hm⟩ := moment_conditions s 0 hη
  filter_upwards [hcut (min γ δ) (by positivity),
    (size_large hw hw').eventually (eventually_gt_atTop 1),
    (limits_grow hw hw' (show 0 < h^2 by positivity)).eventually (eventually_gt_atTop 0),
    (limits_grow hw hw' hh).eventually (eventually_gt_atTop 0),
    (limits_grow hw hw' hh).eventually (short_ratio r B hγ)] with X hx hN hM hH he
  intro inst b hb
  let _ : NeZero (stepLimit (h^2) (size w X)) := ⟨hM.ne'⟩
  let _ : NeZero (stepLimit h (size w X)) := ⟨hH.ne'⟩
  let _ : NeZero (stepLimit h (size w X)).sqrt := ⟨(Nat.sqrt_pos.mpr hH).ne'⟩
  obtain ⟨A,hA,hA',q,b',hc,hf,hf',hv⟩ := hx b hb
  let nu := majorant (N:=size w X) T χ (modulus w X) u b
  have hn : ∀ x, 0 ≤ nu x := majorant_nonneg (primorial_pos _) hN hu b
  obtain ⟨_,hd,h4⟩ := hm d _ (stepLimit (h^2) (size w X)) q nu hn
    (fun I _ _ hi S => (hf' I hi S).trans (min_le_right _ _))
  refine ⟨A,hA,hA',q,?_,hd,h4,hv⟩
  exact hr d _ _ _ _ q b' nu hn (Nat.sqrt_le_self _) he hc
    (fun S => (hf S).trans (min_le_left _ _))
    (fun I _ _ hi S => (hf' I (by omega) S).trans (min_le_left _ _))

def LatticeInput : Prop :=
  ∀ d : ℕ, 0 < d → ∀ k : ℕ, ∀ Q : Family d k,
    Vanishes Q → generalPosition Q → Function.Injective Q → Input Q {0} (1/10) (1/2)

theorem theorem_1 (hg : GridInput) (hi : LatticeInput) : latticeTheorem :=
  Lattice.theorem_1_of_box_estimates hg (fun d hd k Q hq hp hi' =>
    boxes (by norm_num) (by norm_num) (hi d hd k Q hq hp hi'))

end Progressions.Repair
