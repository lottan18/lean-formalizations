import Progressions.Origin
import Progressions.Directions
import Progressions.VanDerCorput
import Progressions.TerminalBound

/-!
# The finite weighted PET average

Each stage keeps two finite sets, s of active functions and t of all
factors. An element of t outside s contributes the majorant. The main
variable runs over an integer interval. Every auxiliary variable runs
from one to H; a PET step appends two new variables.
-/
noncomputable section
open Finset Polynomial PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
open scoped Classical
namespace Progressions.PET
open GCS Reference

variable {ι : Type} {d k n N H M W : ℕ}

def evalY (q : Polynomial R) (v : ℕ → ℤ) (y : ℤ) : ℤ :=
  MvPolynomial.eval v (q.eval (MvPolynomial.C y))

theorem evalY_sub (q q' : Polynomial R) (v : ℕ → ℤ) (y : ℤ) :
    evalY (q-q') v y = evalY q v y - evalY q' v y := by
  simp [evalY]

theorem evalY_shift (q : Polynomial R) (v : ℕ → ℤ) (y : ℤ) (j : ℕ) :
    evalY (taylor (MvPolynomial.X j) q) v y = evalY q v (y+v j) := by
  unfold evalY
  rw [taylor_eval,← eval_map_apply,← eval_map_apply (p:=q)]
  simp

/-- Every coefficient, including the constant term, depends only on
the parameters already introduced. This is separate from the stronger
multilinearity assertion for the leading coefficient. -/
def Scoped (n : ℕ) (p : ι → Y d) :=
  ∀ (u v : ℕ → ℤ), (∀ j < n, u j = v j) →
    ∀ x i y, evalY (p x i) u y = evalY (p x i) v y

theorem scoped_start (P : Family d k) (W : ℕ) : Scoped 0 (initial P W) := by
  intro u v _ x i y
  simp [initial,evalY]

theorem Scoped.step {p : ι → Y d} (hp : Scoped n p) (a : ι) :
    Scoped (n+2) (double n p a id) := by
  intro u v h x i y
  have he := hp u v (fun j hj => h j (by omega))
  have hx : (if x.2 then n+1 else n) < n+2 := by split <;> omega
  simp only [double,id_eq,shift,evalY_shift,Pi.sub_apply,evalY_sub,h _ hx,he]

abbrev Params (n H : ℕ) := Fin n → Fin H

def push (u : Params n H) (h : Fin H) : Params (n+1) H :=
  Fin.snoc (α:=fun _ => Fin H) u h

theorem sample_push (u : Params n H) (h : Fin H) {j : ℕ} (hj : j < n) :
    sample (push u h) j = sample u j := by
  simp only [sample,dif_pos (show j < n+1 by omega),dif_pos hj]
  exact congrArg (fun i : Fin H => (i.val : ℤ)+1)
    (Fin.snoc_castSucc (α:=fun _ => Fin H) h u ⟨j,hj⟩)

theorem sample_last (u : Params n H) (h : Fin H) :
    sample (push u h) n = ((h.val+1:ℕ):ℤ) := by
  simp only [sample,dif_pos (Nat.lt_succ_self n),Nat.cast_add,Nat.cast_one]
  exact congrArg (fun i : Fin H => (i.val : ℤ)+1)
    (Fin.snoc_last (α:=fun _ => Fin H) h u)

theorem average_push (F : Params (n+1) H → ℝ) :
    average F = average (fun u : Params n H => average (fun h : Fin H => F (push u h))) := by
  rw [← average_equiv (Fin.snocEquiv (fun _ => Fin H)),av_prod,average_comm]
  rfl


def pos (N : ℕ) (q : Y d) (u : Params n H) (y : ℤ) : Box d N :=
  fun i => (evalY (q i) (sample u) y : ZMod N)

theorem pos_sub (p q : Y d) (u : Params n H) (y : ℤ) :
    pos N (p-q) u y = pos N p u y - pos N q u y := by
  ext i
  simp only [pos,Pi.sub_apply,evalY_sub,Int.cast_sub]

theorem pos_const {p : ι → Y d} (hp : System n p) (i : Fin d)
    {x a : ι} (h : ¬ 0 < (projected p i a x).natDegree)
    (u : Params n H) (y : ℤ) :
    pos N (p x-p a) u y = pos N (p x-p a) u 0 := by
  ext j
  have hz : ((p x-p a) j).natDegree = 0 :=
    ((hp x a).common j i).trans (Nat.eq_zero_of_le_zero (le_of_not_gt h))
  simp only [pos,evalY]
  rw [eq_C_of_natDegree_eq_zero hz,eval_C,eval_C]

theorem pos_double {p : ι → Y d} (hp : Scoped n p) (a x : ι)
    (u : Params n H) (h h' : Fin H) (y : ℤ) (b : Bool) :
    pos N (double n p a id (x,b)) (push (push u h) h') y =
      pos N (p x-p a) u (y+((if b then h' else h).val+1:ℕ)) := by
  let v := sample (push (push u h) h')
  have he := hp v (sample u) (fun j hj =>
    (sample_push _ _ (Nat.lt_succ_of_lt hj)).trans (sample_push _ _ hj))
  have hv : v (if b then n+1 else n) = (((if b then h' else h).val+1:ℕ):ℤ) := by
    cases b
    · exact (sample_push _ _ (Nat.lt_succ_self n)).trans (sample_last _ _)
    · exact sample_last _ _
  ext i
  simp only [pos,double,id_eq,shift,evalY_shift,Pi.sub_apply,evalY_sub]
  dsimp only [v] at he hv
  rw [hv,he,he]

def factor (s : Finset ι) (ρ : Box d N → ℝ) (f : ι → Box d N → ℝ) (j : ι) :=
  if j ∈ s then f j else ρ

variable [NeZero N]

def row (n H : ℕ) (s t : Finset ι) (p : ι → Y d) (ρ : Box d N → ℝ)
    (f : ι → Box d N → ℝ) (y : ℤ) :=
  average fun u : Params n H => average fun x : Box d N =>
    ∏ j ∈ t, factor s ρ f j (x + pos N (p j) u y)


omit [NeZero N] in
theorem pos_initial (P : Family d k) (W : ℕ) (j : Fin k) (u : Params 0 H) (y : ℕ) :
    pos N (initial P W j) u (y:ℤ) = Progressions.shift P W N y j := by
  ext i
  simp [pos,evalY,initial,Progressions.shift]

theorem row_initial (P : Family d k) (W : ℕ) (ρ : Box d N → ℝ)
    (f : Fin k → Box d N → ℝ) (y : ℕ) :
    row 0 H univ univ (initial P W) ρ f (y:ℤ) =
      mass (fun x => ∏ j, f j (x + Progressions.shift P W N y j)) := by
  rw [Dual.mass_eq_average]
  simp only [row,factor,mem_univ,if_true,pos_initial,average_const]

theorem window_initial (H : ℕ) (P : Family d k) (W : ℕ) (ρ : Box d N → ℝ)
    (f : Fin k → Box d N → ℝ) :
    Terminal.window M (row 0 H univ univ (initial P W) ρ f) = multi P W M f := by
  have he : Icc 1 M = Ico 1 (M+1) := by ext; simp
  rw [Terminal.window,multi,he,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,row_initial,Nat.add_comm y]

omit [NeZero N] in
theorem factor_le {s : Finset ι} {ρ : Box d N → ℝ} {f : ι → Box d N → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (hf : ∀ j ∈ s, ∀ x, |f j x| ≤ ρ x) (j : ι) (x : Box d N) :
    |factor s ρ f j x| ≤ ρ x := by
  by_cases hj : j ∈ s
  · simpa [factor,hj] using hf j hj x
  simp [factor,hj,abs_of_nonneg (hρ x)]

theorem row_bound [NeZero H] {s t : Finset ι} (p : ι → Y d)
    {ρ : Box d N → ℝ} {f : ι → Box d N → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hf : ∀ j ∈ s, ∀ x, |f j x| ≤ ρ x) {L : ℝ} (hL : ∀ x, ρ x ≤ L) (y : ℤ) :
    |row n H s t p ρ f y| ≤ L^t.card := by
  refine (abs_average_le_average_abs _).trans ((average_mono (fun u =>
    (abs_average_le_average_abs _).trans ((average_mono (fun x => ?_)).trans_eq
      (average_const _)))).trans_eq (average_const _))
  rw [abs_prod,← prod_const]
  exact prod_le_prod (fun _ _ => abs_nonneg _) fun j _ =>
    (factor_le hρ hf j _).trans (hL _)

/-- The bound needed for translating an integer interval may be
estimated by a correlation with arbitrary shifts, including collisions.
No pointwise logarithmic upper bound on the sieve weights is used. -/
theorem row_bound_shifts [NeZero H] {s t : Finset ι} (p : ι → Y d)
    {ρ : Box d N → ℝ} {f : ι → Box d N → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hf : ∀ j ∈ s, ∀ x, |f j x| ≤ ρ x) {C : ℝ}
    (hc : ∀ a : Fin t.card → Box d N, average (fun x => ∏ j, ρ (x+a j)) ≤ C)
    (y : ℤ) : |row n H s t p ρ f y| ≤ C := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  refine (abs_average_le_average_abs _).trans ((average_mono (fun u => ?_)).trans_eq
    (average_const C))
  refine (abs_average_le_average_abs _).trans (le_trans (average_mono ?_)
    (hc (fun j => pos N (p (e j).val) u y)))
  intro x
  rw [abs_prod]
  have he := (Equiv.prod_comp e (fun i => ρ (x + pos N (p i.val) u y))).trans
    (prod_coe_sort t (fun i => ρ (x + pos N (p i) u y)))
  exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => factor_le hρ hf j _)).trans_eq he.symm

end Progressions.PET

