import Progressions.Centered
/-! Proposition 4.1. Expand K dual functions, fill the unused vertices with
one, apply Gowers–Cauchy–Schwarz, and estimate the centered diagonal. -/
open Finset PrimeLattice.IndependentBases PrimeLattice.BoxDuals
open PrimeLattice.CoherentDensification PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Dual
open Axis Forms Model
variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I] [Nonempty I]
  {s M d N : ℕ} [NeZero N] [NeZero s] [NeZero M]

def slack (s : ℕ) (I : Type) [Fintype I] [DecidableEq I] (η : ℝ) :=
  (η/2)^Fintype.card (I → V s)

theorem proposition_4_1 (q : A → Fin s → Box d N) {nu : Box d N → ℝ}
    {η : ℝ} (hη : 0 < η)
    (hu : Uniform (groupShift (I:=I) (allShifts M q)) nu (slack s I η))
    (U : I → Box d N → ℝ) (ht : ∀ i, U i ∈ tests M q) :
    |bias nu (fun x => ∏ i, U i x)| ≤ η := by
  classical
  choose F hf he using ht
  let f := fun x => nu x - 1
  let n := Fintype.card (I → V s)
  have hn : 0 < n := Fintype.card_pos
  have hbound : average (fun a : I → A => cubeNorm (joint M q a) f ^ n) ≤ η^n := by
    apply (centered_joint q hu).trans
    unfold n slack
    rw [← mul_pow,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  have hmain := average_le_power_moment_root _ (fun a => cubeNorm_nonneg (joint M q a) f)
    n hn _ hbound
  rw [Real.pow_rpow_inv_natCast hη.le hn.ne'] at hmain
  unfold bias corr
  rw [mass_eq_average]
  simp_rw [he]
  refine (congrArg (fun t : ℝ => |t|) (grouped (root s) (shifts M q) f F)).trans_le ?_
  apply (abs_average_le_average_abs _).trans
  exact (average_mono (fun a => product_bound q a f F hf)).trans hmain

theorem orthogonality (q : A → Fin s → Box d N) {nu : Box d N → ℝ}
    {K : ℕ} {η : ℝ} (hη : 0 < η)
    (hu : ∀ j : ℕ, j ≤ K → Uniform
      (groupShift (I:=Fin (j+1)) (allShifts M q)) nu (slack s (Fin (j+1)) η)) :
    Orthogonal nu (tests M q) K η := by
  intro j hj U ht
  let B : Fin (j+1) → Box d N → ℝ := Fin.cons (fun _ => 1) U
  have hb : ∀ i, B i ∈ tests M q := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [B] using (tests_one (M:=M) q)
    | succ i => simpa [B] using ht i
  simpa only [Fin.prod_univ_succ,B,Fin.cons_zero,Fin.cons_succ,one_mul]
    using proposition_4_1 q hη (hu j hj) B hb

end Progressions.Dual
