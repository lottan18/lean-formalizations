import Progressions.Detect

/-! From a finite concatenation implication to the detection property.
Gowers–Cauchy–Schwarz is applied to each parameter separately before
averaging. For the fixed directions use the rerooted dual of f itself. -/
open Finset PrimeLattice.IndependentBases PrimeLattice.BoxDuals
open PrimeLattice.CoherentDensification PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Repair
open Progressions.Dual Model
variable {d N s r M H : ℕ} [NeZero N] {A : Type} [Fintype A]

/-- This is the sole concatenation hypothesis. Its input and output are
finite cube powers of the same real function. -/
def Concatenation (M H : ℕ) (q : A → Fin s → Box d N) (b : Fin r → Box d N)
    (a κ : ℝ) : Prop :=
  ∀ f : Box d N → ℝ, unit f →
    a^(2^s:ℕ) ≤ average (fun x => cubeNorm (shifts M q x) f ^ (2^s:ℕ)) →
    κ < cubeNorm (shifts H (fun _ : Unit => b) ()) f ^ (2^r:ℕ)

omit [Fintype A] in
theorem slice_bound [NeZero M] (q : A → Fin s → Box d N) (x : A)
    (F : V s → Box d N → ℝ) (hf : ∀ v, v ≠ root s → ∀ y, |F v y| ≤ 1) :
    |cubeForm (shifts M q x) F| ≤ cubeNorm (shifts M q x) (F (root s)) := by
  have hg : |cubeForm (shifts M q x) F| ≤ ∏ v, cubeNorm (shifts M q x) (F v) :=
    GCS.gcs_equiv (fun y : Fin s → Fin M => offset (q x) y)
      (Equiv.refl _) (Equiv.refl _) _ (fun _ _ => rfl) F
  apply hg.trans
  rw [← mul_prod_erase univ _ (mem_univ (root s))]
  apply mul_le_of_le_one_right (cubeNorm_nonneg _ _)
  apply prod_le_one (fun _ _ => cubeNorm_nonneg _ _)
  intro v hv
  rw [← cubeNorm_one (shifts M q x)]
  exact cubeNorm_mono_abs _ _ _ (hf v (mem_erase.mp hv).1)

theorem variable_pair_bound [NeZero M] (q : A → Fin s → Box d N)
    (f D : Box d N → ℝ) (hD : D ∈ tests M q) :
    |pair f D| ≤ average (fun x => cubeNorm (shifts M q x) f) := by
  obtain ⟨F,hf,rfl⟩ := hD
  let G := fun v => if v = root s then f else F v
  have hg : G (root s) = f := by simp [G]
  have he : rerootedDual (allShifts M q) (root s) F =
      rerootedDual (allShifts M q) (root s) G := by
    funext y
    unfold rerootedDual
    congr 1
    funext t
    apply prod_congr rfl
    intro v hv
    simp [G,(mem_erase.mp hv).1]
  have hG : ∀ v, v ≠ root s → ∀ y, |G v y| ≤ 1 :=
    fun v hv y => by simpa [G,hv] using hf v hv y
  have hpair : pair f (rerootedDual (allShifts M q) (root s) F) =
      average (fun x => cubeForm (shifts M q x) G) := by
    rw [pair,mass_eq_average,he]
    have hp := pairing_rerooted_eq_cube (allShifts M q) (root s) G
    rw [hg,cubeForm,average_prod_type] at hp
    exact hp
  rw [hpair]
  apply (abs_average_le_average_abs _).trans
  exact average_mono fun x => (slice_bound q x G hG).trans_eq (by rw [hg])

theorem variable_pair_moment [NeZero M] [Nonempty A] (q : A → Fin s → Box d N)
    {a : ℝ} (ha : 0 < a) (f D : Box d N → ℝ) (hD : D ∈ tests M q) (hp : a ≤ pair f D) :
    a^(2^s:ℕ) ≤ average (fun x => cubeNorm (shifts M q x) f ^ (2^s:ℕ)) := by
  let k := (2^s:ℕ)
  let L := fun x => cubeNorm (shifts M q x) f
  have hk : 0 < k := by unfold k; positivity
  have hl : ∀ x, 0 ≤ L x := fun x => cubeNorm_nonneg _ _
  have hmean := average_le_power_moment_root L hl k hk _ le_rfl
  have h := hp.trans ((le_abs_self _).trans ((variable_pair_bound q f D hD).trans hmean))
  have hpow := pow_le_pow_left₀ ha.le h k
  rw [Real.rpow_inv_natCast_pow (average_nonneg _ (fun x => pow_nonneg (hl x) k)) hk.ne'] at hpow
  exact hpow

theorem fixed_pair_power (b : Fin r → Box d N) (f : Box d N → ℝ) :
    |pair f (rerootedDual (allShifts H (fun _ : Unit => b)) (root r) (fun _ => f))| =
      cubeNorm (shifts H (fun _ : Unit => b) ()) f ^ (2^r:ℕ) := by
  have hcard : Fintype.card (V r) = 2^r := by simp [V,GCS.Bits]
  rw [← hcard,cubeNorm_pow_card,pair,mass_eq_average,
    pairing_rerooted_eq_cube (allShifts H (fun _ : Unit => b)) (root r) (fun _ => f)]
  unfold cubeForm
  rw [average_prod_type]
  simp only [allShifts,shifts,average_const]

theorem detects_of_concatenation [NeZero M] [Nonempty A] (q : A → Fin s → Box d N)
    (b : Fin r → Box d N) {a κ : ℝ} (ha : 0 < a) (hc : Concatenation M H q b a κ)
    (D : Box d N → ℝ) (hD : D ∈ tests M q) :
    detects D (tests H (fun _ : Unit => b)) a κ := by
  intro f hf hp
  refine ⟨_,⟨fun _ => f,fun _ _ => hf,rfl⟩,?_⟩
  rw [fixed_pair_power]
  exact hc f hf (variable_pair_moment q ha f D hD hp)

end Progressions.Repair
