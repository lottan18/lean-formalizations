import Progressions.SmallSteps
import Progressions.Edges
import Mathlib.Data.Fintype.EquivFin
open Filter Real Finset
noncomputable section
namespace Progressions

variable {d k : ℕ}

/-- Recurrence (Theorem E of the lattice paper, Theorem C of the twin paper)
with uniform constants for Q(y) = P(Wy)/W. -/
def Recurrence (P : Family d k) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
    ∀ W N : ℕ, ∀ [NeZero N], 0 < W → Dense P W M N δ c

def Models (P : Family d k) (W M N : ℕ) [NeZero N] (ν : Box d N → ℝ) (τ : ℝ) : Prop :=
  ∀ f : Box d N → ℝ, Bounded f ν → ∃ g : Box d N → ℝ,
    Bounded g (fun _ => 2) ∧ |mass f - mass g| ≤ τ ∧ |avg P W M f - avg P W M g| ≤ τ

def Approximation (P : Family d k) (H : Finset ℕ) (a η : ℝ) (L : ℕ)
    (χ : ℝ → ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ᶠ X : ℕ in atTop, ∀ [NeZero (size a X)],
    ∀ b ∈ residues d H (modulus a X),
      Models P (modulus a X) (stepLimit L (size a X)) (size a X)
        (majorant H χ (modulus a X) η b) τ

def TransferInput (P : Family d k) (H : Finset ℕ) (a ε : ℝ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∃ η : ℝ, 0 < η ∧ η < ε/2 ∧
    ∃ χ, Cutoff χ ∧ Approximation P H a η L χ

theorem limits_grow {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {L : ℕ} (hl : 0 < L) :
    Tendsto (fun X => stepLimit L (size a X)) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [(size_large ha ha').eventually (log_large (m+1))] with X hx
  apply Nat.le_floor
  have h1 : 1 ≤ log (size a X) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  exact le_trans (by rw [pow_one];linarith : (m:ℝ) ≤ log (size a X)^1)
    (pow_le_pow_right₀ h1 hl)

def Sparse (P : Family d k) (H : Finset ℕ) (ε : ℝ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
   ∀ A : Finset (Vec d), inside A X → OnSupport A H ε →
     δ * volume d (exponent d H) X ≤ A.card →
     ∃ x y, inBox P A x y ∧ (y:ℝ) < log X ^ L

theorem sparse_of_inputs {P : Family d k} {H : Finset ℕ} {a ε : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (he : 0 < ε) (hp : Vanishes P)
    (hr : Recurrence P) (ht : TransferInput P H a ε) : Sparse P H ε := by
  obtain ⟨L,hL,η,hη,hη',χ,hχ,ht⟩ := ht
  refine ⟨4+L+1,by omega,fun δ hd => ?_⟩
  let ρ := target d H η δ
  have hρ : 0 < ρ := target_pos hd hη d H
  obtain ⟨c,hc,hc'⟩ := hr (ρ/4) (by positivity)
  let τ := min (ρ/2) (c/2)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  filter_upwards [eventually_gt_atTop 1,(size_large ha ha').eventually (eventually_gt_atTop 1),
    size_sq ha ha',modulus_bound ha ha',log_margin ha ha' he 4,
    edge_small ha ha' hd d (exponent d H),small_steps ha ha' hp L,
    lifted_step ha ha' L,ht τ hτ,(limits_grow ha ha' hL).eventually hc']
    with X hX hN hs hw hw' hedge hsmall hstep ht' hrec
  intro A hi hA hsize
  let _ : NeZero (size a X) := ⟨by omega⟩
  have hW : 0 < modulus a X := primorial_pos _
  obtain ⟨b,hb,hf⟩ := w_trick (N:=size a X) hd hη he hX hW rfl hN (Nat.succ_pos _)
    (hw.trans hw'.le) (size_log hX hs) (fun _ h => Nat.prime_of_mem_primesLE h)
    (primorial_eq_prod_primesLE (level a X)) hA hi hsize hedge
  have hdom := dominated hχ hW hN (Nat.lt_succ_sqrt' (size a X)).le hη he hη' hA b
  obtain ⟨g,hg,hm,havg⟩ := ht' b hb _ hdom
  have hpos := positive_of_model hc (hrec (modulus a X) (size a X) hW) hf hg
    (hm.trans (min_le_left _ _)) (havg.trans (min_le_right _ _))
  obtain ⟨x,y,hxy,hy⟩ := extract hp hW hsmall hpos
  exact ⟨x,y,hxy,(Nat.cast_le.mpr hy).trans_lt hstep⟩

/-- Repeated polynomials impose the same membership condition. Remove them
before applying the multilinear estimates, which require distinct forms. -/
theorem sparse_dedup {P : Family d k} {H : Finset ℕ} {ε : ℝ}
    (hp : Vanishes P) (hg : generalPosition P)
    (hr : ∀ l, ∀ Q : Family d l, Vanishes Q → generalPosition Q →
      Function.Injective Q → Sparse Q H ε) : Sparse P H ε := by
  classical
  let e := (Fintype.equivFin (Set.range P)).symm
  let Q := fun j => (e j).val
  have hi : Function.Injective Q := fun _ _ h => e.injective (Subtype.ext h)
  have hv : Vanishes Q := by
    intro j i
    obtain ⟨u,hu⟩ := (e j).property
    rw [show Q j = P u from hu.symm]
    exact hp u i
  have hq : generalPosition Q := by
    intro a b hab i i'
    obtain ⟨u,hu⟩ := (e a).property
    obtain ⟨v,hv⟩ := (e b).property
    have hne : u ≠ v := by
      rintro rfl
      exact hab (hi (hu.symm.trans hv))
    rw [show Q a = P u from hu.symm, show Q b = P v from hv.symm]
    exact hg u v hne i i'
  obtain ⟨L,hl,h⟩ := hr _ Q hv hq hi
  refine ⟨L,hl,fun δ hd => ?_⟩
  filter_upwards [h δ hd] with X hX
  intro A ha hs hc
  obtain ⟨x,y,⟨hx,hy,hxy⟩,hy'⟩ := hX A ha hs hc
  refine ⟨x,y,⟨hx,hy,?_⟩,hy'⟩
  intro j
  obtain ⟨u,hu⟩ := e.surjective ⟨P j,Set.mem_range_self j⟩
  rw [← show Q u = P j from congrArg Subtype.val hu]
  exact hxy u

end Progressions
