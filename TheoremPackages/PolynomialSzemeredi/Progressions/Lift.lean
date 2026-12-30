import Progressions.Statements
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Order.Interval.Finset.Nat

/-! Polynomial rescaling, cyclic averages and elimination of wraparound.
The margin B is supplied by the application, independently of the residue. -/
open Finset Polynomial
noncomputable section
namespace Progressions

abbrev Box (d N : ℕ) := Fin d → ZMod N
def rescale (W : ℕ) (P : Polynomial ℤ) : Polynomial ℤ :=
  (P.divX.comp (C (W:ℤ) * X)) * X

@[simp] theorem rescale_zero (W : ℕ) (P : Polynomial ℤ) : (rescale W P).eval 0 = 0 := by
  simp [rescale]

theorem rescale_spec (W : ℕ) (P : Polynomial ℤ) (h : P.eval 0 = 0) (y : ℕ) :
    (W:ℤ) * (rescale W P).eval (y:ℤ) = P.eval ((W*y:ℕ):ℤ) := by
  have hz : P.coeff 0 = 0 := by simpa [coeff_zero_eq_eval_zero] using h
  have e := congrArg (eval ((W*y:ℕ):ℤ)) (divX_mul_X_add P)
  simp only [hz,eval_add,eval_C,eval_mul,eval_X,Nat.cast_mul,add_zero] at e
  simp only [rescale,eval_mul,eval_comp,eval_C,eval_X]
  rw [Nat.cast_mul,← e]
  ring

variable {d k N : ℕ} [NeZero N]
def mass (f : Box d N → ℝ) : ℝ := (∑ x, f x) / (N:ℝ)^d

def shift (P : Family d k) (W N y : ℕ) (j : Fin k) : Box d N :=
  fun i => (((rescale W (P j i)).eval (y:ℤ) : ℤ) : ZMod N)

def multi (P : Family d k) (W M : ℕ) (f : Fin k → Box d N → ℝ) : ℝ :=
  (∑ y ∈ Icc 1 M, mass (fun x => ∏ j, f j (x + shift P W N y j))) / M

def avg (P : Family d k) (W M : ℕ) (f : Box d N → ℝ) := multi P W M (fun _ => f)

def window (B : ℕ) (x : Box d N) : Prop :=
  ∀ i, B ≤ (x i).val ∧ (x i).val + B ≤ N

def restored (W : ℕ) (b : Vec d) (x : Box d N) : Vec d := fun i => W * (x i).val + b i

def points (A : Finset (Vec d)) (W B : ℕ) (b : Vec d) (N : ℕ) [NeZero N] :
    Finset (Box d N) := by
  classical
  exact univ.filter fun x => window B x ∧ restored W b x ∈ A

def weight (A : Finset (Vec d)) (W B : ℕ) (b : Vec d) (c : ℝ) (x : Box d N) : ℝ := by
  classical
  exact if x ∈ points A W B b N then c else 0

theorem weight_mass (A : Finset (Vec d)) (W B : ℕ) (b : Vec d) (c : ℝ) :
    mass (N:=N) (weight A W B b c) = (points A W B b N).card * c / (N:ℝ)^d := by
  classical
  simp [mass,weight]

theorem occupied {A : Finset (Vec d)} {W B M : ℕ} {b : Vec d} {c : ℝ} {P : Family d k}
    (h : 0 < avg (N:=N) P W M (weight A W B b c)) :
    ∃ y ∈ Icc 1 M, ∃ x : Box d N, ∀ j, x + shift P W N y j ∈ points A W B b N := by
  classical
  by_contra! hn
  have hz (y : ℕ) (hy : y ∈ Icc 1 M) :
      mass (N:=N) (fun x => ∏ j, weight A W B b c (x + shift P W N y j)) = 0 := by
    unfold mass
    rw [sum_eq_zero,zero_div]
    intro x _
    obtain ⟨j,hj⟩ := hn y hy x
    exact prod_eq_zero (mem_univ j) (by simp [weight,hj])
  unfold avg multi at h
  rw [sum_eq_zero hz,zero_div] at h
  exact (lt_irrefl _) h

theorem unwrap {B : ℕ} (x : ZMod N) (t : ℤ)
    (ht : |t| < (B:ℤ)) (hz : B ≤ (x + (t : ZMod N)).val ∧
      (x + (t : ZMod N)).val + B ≤ N) :
    0 < x.val ∧ ((x + (t : ZMod N)).val:ℤ) = x.val + t := by
  let z := x + (t:ZMod N)
  change B ≤ z.val ∧ z.val + B ≤ N at hz
  have ⟨hl,hu⟩ := abs_lt.mp ht
  have hlo : 0 < (z.val:ℤ) - t := by omega
  have hhi : (z.val:ℤ) - t < N := by omega
  have he : (((z.val:ℤ)-t : ℤ) : ZMod N) = x := by
    rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact add_sub_cancel_right _ _
  have eq := ZMod.val_intCast (n:=N) ((z.val:ℤ)-t)
  rw [he,Int.emod_eq_of_lt hlo.le hhi] at eq
  change 0 < x.val ∧ (z.val:ℤ) = _
  omega

def Small (P : Family d k) (W M B : ℕ) : Prop :=
  ∀ y ∈ Icc 1 M, ∀ j i, |(rescale W (P j i)).eval (y:ℤ)| < (B:ℤ)

theorem extract {A : Finset (Vec d)} {W B M : ℕ} {b : Vec d} {c : ℝ} {P : Family d k}
    (hp : Vanishes P) (hw : 0 < W) (hb : Small P W M B)
    (h : 0 < avg (N:=N) P W M (weight A W B b c)) :
    ∃ x y, inBox P A x y ∧ y ≤ W*M := by
  classical
  obtain ⟨y,hy,x,hx⟩ := occupied h
  have ⟨hy1,hyM⟩ := mem_Icc.mp hy
  by_cases hk : k = 0
  · subst k
    exact ⟨fun _ => 1,W*y,⟨fun _ => Nat.one_pos,by positivity,fun j => Fin.elim0 j⟩,
      Nat.mul_le_mul_left _ hyM⟩
  have hm j : window B (x + shift P W N y j) ∧ restored W b (x + shift P W N y j) ∈ A :=
    (mem_filter.mp (hx j)).2
  have hu j i := unwrap (x i) _ (hb y hy j i) ((hm j).1 i)
  refine ⟨restored W b x,W*y,⟨?_,by positivity,?_⟩,Nat.mul_le_mul_left _ hyM⟩
  · intro i
    have hxi := (hu ⟨0,Nat.pos_of_ne_zero hk⟩ i).1
    unfold restored
    positivity
  · intro j
    refine ⟨_,(hm j).2,fun i => ?_⟩
    simp only [restored,Pi.add_apply,shift,Nat.cast_add,Nat.cast_mul,(hu j i).2]
    have e := rescale_spec W _ (hp j i) y
    rw [Nat.cast_mul] at e
    rw [← e]
    ring

end Progressions
