import Progressions.PETDescent
import Progressions.PETPadding
import Progressions.Inputs

/-! Lemma 3.3 and Corollary 3.1. Use the same set of parameters for all
the distinguished vertices, retaining every actual direction. The box
comparison is applied separately to each embedded list. -/

open Finset Filter PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Reference
open PET Progressions.Dual
open scoped Classical
variable {s t m n H B Y d k W N : ℕ} [NeZero N] {P : Family d k}

def blend (ν : Box d N → ℝ) := fun x => (ν x + 1) / 2

theorem multi_scale (P : Family d k) (W Y : ℕ) (f : Fin k → Box d N → ℝ) (c : ℝ) :
    multi P W Y (fun j x => c * f j x) = c^k * multi P W Y f := by
  simp only [multi,mass,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← mul_sum,mul_div_assoc]

theorem form_scale (q : Params m H → Fin s → Box d N) (f : Box d N → ℝ) :
    |Form B q (fun x => (2:ℝ)⁻¹ * f x)| ≤ |Form B q f| := by
  rw [Form,Form,cubeForm_mul_constant _ (fun _ => f),abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (by norm_num)

def accuracy (k : ℕ) (τ : ℝ) := min 1 ((2:ℝ)⁻¹^k * τ)
def precision (P : Family d k) (τ : ℝ) :=
  tolerance (budgetNodes P) (budgetSteps P) (accuracy k τ)
def thresholdPET (P : Family d k) (τ : ℝ) :=
  min 1 (precision P τ) ^ (2 ^ slots k (budgetNodes P) : ℕ)

lemma precision_pos {τ : ℝ} (hτ : 0 < τ) (P : Family d k) : 0 < precision P τ :=
  tolerance_pos (by unfold accuracy; positivity) _ _

lemma thresholdPET_pos {τ : ℝ} (hτ : 0 < τ) (P : Family d k) : 0 < thresholdPET P τ := by
  have := precision_pos hτ P
  unfold thresholdPET
  positivity

def parameters (P : Family d k) := 2*budgetSteps P+1

def TestAt (P : Family d k) (W H B Y : ℕ) (ν : Box d N → ℝ) (ε : ℝ) : Prop :=
  FiniteTests P W (2*budgetSteps P) (budgetNodes P) H B Y (blend ν) ε


/- A single list works for every root, every tolerance and all lengths. -/
set_option maxHeartbeats 700000 in
theorem all_roots (i : Fin d) (hz : Vanishes P) (hg : generalPosition P)
    (hi : Function.Injective P) (hw : 1 < W) :
    ∃ Q : Slopes (slots k (budgetNodes P)) d, Produced P W (parameters P) Q ∧
      Eligible (parameters P) (W ^ exponent P (parameters P)) Q ∧
      ∀ {N H B Y : ℕ} [NeZero N] [NeZero H] [NeZero B] [NeZero Y]
        {ν : Box d N → ℝ} {τ : ℝ}, 0 < τ → TestAt P W H B Y ν (precision P τ) →
        VonNeumann P W B Y (variableBox N H (parameters P) Q) ν (thresholdPET P τ) τ := by
  choose n hn l hl hu q hq hne hrow using
    (fun r => root_bound i P hz hg hi r (zero_lt_one.trans hw))
  have hnm (r : Fin k) : n r ≤ parameters P := (hn r).trans (Nat.le_succ _)
  obtain ⟨hpa,hpn⟩ := pad_all q (fun r => (hq r).extend (hnm r)) hne (budgetNodes P)
  refine ⟨_,hpa,hpa.admissible hg hw (fun j => ⟨i,hpn j i⟩),?_⟩
  intro N H B Y _ _ _ _ ν τ ht htests r F hF hc
  have hr := (hq r).admissible hg hw (fun j => ⟨i,hne r j i⟩)
  have hc' := form_of_large_box (M:=B) (H:=H) (N:=N) (hl r) hr.good (hnm r)
    (place r (hu r)) (pad_place q r (hu r)) (precision_pos ht P) (F r) hc
  have hd : 0 < accuracy k τ := by unfold accuracy; positivity
  have hf (j : Fin k) (x : Box d N) : |(2:ℝ)⁻¹ * F j x| ≤ blend ν x := by
    rw [abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    unfold blend
    linarith [hF j x]
  have hv := hrow r htests (precision_pos ht P) hd (min_le_left _ _) le_rfl
    (fun j x => (2:ℝ)⁻¹ * F j x) hf ((form_scale _ _).trans hc')
  rw [multi_scale,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)⁻¹ ^ k)] at hv
  exact le_of_mul_le_mul_left (hv.trans (min_le_right _ _)) (by positivity)


theorem level_grows {w : ℝ} (hw : 0 < w) : Tendsto (level w) atTop atTop := by
  have hl := Real.tendsto_log_atTop
  have h : Tendsto (fun X : ℕ => w * Real.log (Real.log (Real.log X))) atTop atTop :=
    (hl.comp (hl.comp (hl.comp tendsto_natCast_atTop_atTop))).const_mul_atTop hw
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.eventually (eventually_ge_atTop (b:ℝ))] with X hx
  exact Nat.le_floor hx

theorem modulus_gt {w : ℝ} (hw : 0 < w) : ∀ᶠ X : ℕ in atTop, 1 < modulus w X := by
  filter_upwards [(level_grows hw).eventually (eventually_ge_atTop 2)] with X hx
  exact (Nat.le_of_dvd (primorial_pos _) Nat.prime_two.dvd_primorial).trans (primorial_mono hx)

def MomentTests (P : Family d k) (T : Finset ℕ) (w : ℝ) (χ : ℝ → ℝ) : Prop :=
  ForScales fun u h => ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ [NeZero (size w X)], ∀ b ∈ residues d T (modulus w X),
    TestAt (N:=size w X) P (modulus w X) (stepLimit h (size w X)) (stepLimit (h^2) (size w X))
      (stepLimit (2*h^2) (size w X)) (majorant T χ (modulus w X) u b) ε

/-- Corollary 3.1 from the three kinds of estimates on the majorant alone. -/
theorem pet_of_moments {T : Finset ℕ} {w : ℝ} {χ : ℝ → ℝ} (hd : 0 < d)
    (hz : Vanishes P) (hg : generalPosition P) (hi : Function.Injective P)
    (hw : 0 < w) (hw' : w ≤ 1) (h : MomentTests P T w χ) :
    PETBound P T w χ := by
  obtain ⟨z,hz',hh⟩ := h
  refine ⟨parameters P,slots k (budgetNodes P),exponent P (parameters P),
    Nat.succ_pos _,slots_pos _ _,z,hz',?_⟩
  intro u hu hu'
  filter_upwards [hh u hu hu',eventually_gt_atTop 0] with a ha hap
  intro τ ht
  refine ⟨thresholdPET P τ,thresholdPET_pos ht P,?_⟩
  filter_upwards [ha _ (precision_pos ht P),modulus_gt hw,
    (limits_grow hw hw' hap).eventually (eventually_gt_atTop 0),
    (limits_grow hw hw' (show 0 < a^2 by positivity)).eventually (eventually_gt_atTop 0),
    (limits_grow hw hw' (show 0 < 2*a^2 by positivity)).eventually (eventually_gt_atTop 0)]
    with X hX hW hH hB hY
  intro inst b hb
  let : NeZero (stepLimit a (size w X)) := ⟨hH.ne'⟩
  let : NeZero (stepLimit (a^2) (size w X)) := ⟨hB.ne'⟩
  let : NeZero (stepLimit (2*a^2) (size w X)) := ⟨hY.ne'⟩
  obtain ⟨Q,hQ,hg',hv⟩ := all_roots ⟨0,hd⟩ hz hg hi hW
  exact ⟨Q,hQ,hg'.nonzero,hg'.small,hv ht (hX b hb)⟩

end Progressions.Reference
