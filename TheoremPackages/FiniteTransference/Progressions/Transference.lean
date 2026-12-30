import Progressions.Dual
import Progressions.Recurrence
open Finset Filter PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
noncomputable section
namespace Progressions.Dual
open Model

variable {d k N s : ℕ} [NeZero N] {A : Type} [Fintype A]

def Doubled (M : ℕ) (q : A → Fin s → Box d N) (nu : Box d N → ℝ) (γ : ℝ) : Prop :=
  average (fun a => average (fun b =>
    cubeNorm (crossShift (shifts M q a) (shifts M q b)) (fun x => nu x - 1) ^
      Fintype.card (V s × V s))) ≤ γ

def Fourth (M : ℕ) (q : A → Fin s → Box d N) (nu : Box d N → ℝ) (C : ℝ) : Prop :=
  ∀ v, v ≠ root s → average (fun x =>
    rerootedDual (allShifts M q) v (fun _ y => nu y + 1) x ^ 4) ≤ C

/-- Corollary 3.1 in the small-norm form needed after telescoping.
M is the box side length and Y is the count length in (3.1). -/
def VonNeumann (P : Family d k) (W M Y : ℕ) (q : A → Fin s → Box d N)
    (nu : Box d N → ℝ) (θ τ : ℝ) : Prop :=
  ∀ j : Fin k, ∀ F : Fin k → Box d N → ℝ, (∀ i x, |F i x| ≤ nu x + 1) →
    |cubeForm (allShifts M q) (fun _ => F j)| ≤ θ → |multi P W Y F| ≤ τ

theorem comparison {M W Y : ℕ} {q : A → Fin s → Box d N}
    {P : Family d k} {nu f g : Box d N → ℝ} {θ τ : ℝ} (ht : 0 < τ)
    (hv : VonNeumann P W M Y q nu θ (τ / (k+1)))
    (hf : Bounded f nu) (hg : Bounded g (fun _ => 1))
    (hc : |cubeForm (allShifts M q) (fun _ x => f x - g x)| ≤ θ) :
    |avg P W Y f - avg P W Y g| ≤ τ := by
  have hm : Mixed P W Y f g (τ/(k+1)) := by
    intro j F hj hF
    apply hv j F
    · intro i x
      have ⟨hp,hu⟩ := hf x
      have ⟨hq,hr⟩ := hg x
      change g x ≤ 1 at hr
      rw [abs_le]
      by_cases he : i = j
      · rw [he,hj,Pi.sub_apply];constructor <;> linarith
      · rcases hF i he with hh | hh <;> rw [hh] <;> constructor <;> linarith
    · rw [hj]
      exact hc
  apply (telescope hm).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

/-- Corollary 4.2 and the count comparison. The order K and tolerance η
are selected before the prime cutoff. The proof follows (4.21)–(4.23). -/
theorem tolerances (s : ℕ) {C τ θ : ℝ} (hC : 0 ≤ C) (ht : 0 < τ) (hθ : 0 < θ) :
    ∃ K : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ d k W N M Y : ℕ, ∀ [NeZero N] [NeZero M], ∀ {A : Type} [Fintype A] [Nonempty A],
    ∀ (P : Family d k) (q : A → Fin s → Box d N) (nu : Box d N → ℝ),
    (∀ x, 0 ≤ nu x) → Orthogonal nu (tests M q) K η →
    Doubled M q nu η → Fourth M q nu C →
    VonNeumann P W M Y q nu θ (τ / (k+1)) → Models P W Y N nu τ := by
  obtain ⟨β,γ,hβ,hγ,hd⟩ := exists_coherent_self_cube_accuracy
    (V:=V s) 1 2 C θ le_rfl (by norm_num) hC hθ
  obtain ⟨K,η,hη,hm⟩ := theorem_D (lt_min hβ ht)
  refine ⟨K,min 1 (min η γ),by positivity,?_⟩
  intro d k W N M Y hN hM A hA hA' P q nu hn ho hdoub hfour hv f hf
  have hmass := mean_upper ho (min_le_left _ _)
  rw [mass_eq_average] at hmass
  have ho' : Orthogonal nu (tests M q) K η := fun j hj U hu =>
    (ho j hj U hu).trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨g,hg,he⟩ := hm d N _ (tests_bound q) nu ho' f hf
  refine ⟨g,fun x => ⟨(hg x).1,(hg x).2.trans (by norm_num)⟩,
    (mass_close he).trans (min_le_right _ _),comparison ht hv hf hg ?_⟩
  exact hd (shifts M q) (root s) nu f g hn (fun x => (hf x).1) (fun x => (hg x).1)
    (fun x => by rw [one_mul]; exact (hf x).2) (fun x => (hg x).2) hmass
    (cross_gcs M q)
    (le_trans hdoub ((min_le_right _ _).trans (min_le_right _ _))) hfour
    (base (M:=M) (q:=q) (fun u hu => (he u hu).trans (min_le_left _ _)) nu)

end Progressions.Dual
