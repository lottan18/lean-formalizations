import Progressions.Rebase
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Terminal
open Progressions.Dual
variable {d N s M B : ℕ} [NeZero N] {A : Type} [Fintype A]
variable (q c : A → Fin s → Box d N) (f : Box d N → ℝ)
  (g : Fin s → Box d N → ℝ) (U : A → ℤ → Box d N → ℝ)

theorem root_cube : average (block univ (rootAt q f B)) =
    cubeForm (allShifts B q) (fun _ => f) := by
  have hc : corners (univ : Finset (Fin s)) = univ := by ext; simp
  rw [cubeForm]
  conv => rhs; rw [GCS.av_prod,average_comm]
  conv => lhs; rw [GCS.av_prod]
  congr 1
  funext t
  rw [GCS.av_prod]
  simp only [block,hc,rootAt,allShifts,shifts]

variable (ρ : Box d N → ℝ)

def Mj (B M : ℕ) (j : ℕ) :=
  moment (block univ (rootAt q ρ B))
    (remaining (restAt q U B M) (activeAt q c (fun _ => ρ) B M)) j

def faces (B M : ℕ) :=
  ∏ j, average (block (univ.erase j) (activeAt q c (fun _ => ρ) B M j))

def removed (B M : ℕ) :=
  let m := Mj q c U ρ B M
  Real.sqrt (m 0 * (m 2 - 2 * m 1 + m 0))

variable [Nonempty A] [NeZero M] [NeZero B] [NeZero s]

/-- The finite terminal estimate (3.24)–(3.31), including all error
terms. Each coefficient on the right is an explicit finite average.
U is the product over inactive nodes. Its signs are unrestricted. -/
theorem terminal_bound (hf : ∀ x, |f x| ≤ ρ x) (hg : ∀ i x, |g i x| ≤ ρ x) :
    |moved q c f g U B M| ^ (2^s) ≤
      (|cubeForm (allShifts B q) (fun _ => f)| + removed q c U ρ B M) *
        faces q c ρ B M := by
  let v := activeAt q c (fun _ => ρ) B M
  let r := rootAt q f B
  let u := restAt q U B M
  let a := average (weighted (core r u) v)
  have hn : 0 ≤ faces q c ρ B M := by
    apply prod_nonneg
    intro j _
    apply average_nonneg
    intro p
    exact prod_nonneg fun _ _ => (abs_nonneg _).trans (hf _)
  have hh := weighted_von_neumann (core r u) (activeAt q c g B M) v
    (active_missing _ _ _) (active_missing _ _ _) (fun j _ _ => hg j _)
  rw [Fintype.card_fin] at hh
  apply hh.2.trans
  apply mul_le_mul_of_nonneg_right _ hn
  have he : |a - average (block univ r)| ≤ removed q c U ρ B M :=
    Real.le_sqrt_of_sq_le (estimate r (rootAt q ρ B) u v (fun _ _ => hf _))
  unfold r at he
  rw [root_cube] at he
  change a ≤ _
  linarith [(abs_le.mp he).2,le_abs_self (cubeForm (allShifts B q) (fun _ => f))]

theorem original_bound (hf : ∀ x, |f x| ≤ ρ x) (hg : ∀ i x, |g i x| ≤ ρ x)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ y, |raw q c f g U y| ≤ C) :
    (max (|window M (raw q c f g U)| - 2*(s*B:ℕ)*C/M) 0) ^ (2^s) ≤
      (|cubeForm (allShifts B q) (fun _ => f)| + removed q c U ρ B M) *
        faces q c ρ B M := by
  refine le_trans (pow_le_pow_left₀ (le_max_right _ _) ?_ _) (terminal_bound q c f g U ρ hf hg)
  apply max_le _ (abs_nonneg _)
  have he := abs_sub_abs_le_abs_sub (window M (raw q c f g U)) (moved q c f g U B M)
  linarith [shift_cost (B:=B) (M:=M) q c f g U hC h]

end Progressions.Terminal
