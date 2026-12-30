import Progressions.ShortShiftAux

/-!
For fixed directions, a product of long dual functions is uniformly close
to an average of short dual functions. Freeze the long samples, group the
vertex factors, and insert the same pair of short samples in every long
test in each direction. The boundary cost is uniform in the underlying
finite abelian group.
-/
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.TerminalBoxes PrimeLattice.BoxDuals
noncomputable section
namespace Progressions.Dual
open GCS

variable {d N s M R k : ℕ}

namespace Short

def atom (q : Fin s → Box d N) (G : V s → Box d N → ℝ)
    (x : Box d N) (t : T s M) :=
  ∏ v ∈ univ.erase (root s), G v (x + delta q t v)

theorem eval (q : Fin s → Box d N) (G : V s → Box d N → ℝ) (x : Box d N) :
    rerootedDual (allShifts M (fun _ : Unit => q)) (root s) G x =
      average (atom (M:=M) q G x) := by
  rw [rerootedDual,av_prod]
  exact average_const (X:=Unit) (average (atom (M:=M) q G x))

def raw (q : Fin s → Box d N) (F : Fin k → V s → Box d N → ℝ)
    (x : Box d N) (t : Fin k → T s M) :=
  ∏ j, atom q (F j) x (t j)

def freeze (q : Fin s → Box d N) (F : Fin k → V s → Box d N → ℝ)
    (t : Fin k → T s M) (v : V s) (x : Box d N) :=
  ∏ j, F j v (x + delta q (t j) v)

def shortTest (R : ℕ) (q : Fin s → Box d N) (F : Fin k → V s → Box d N → ℝ)
    (t : Fin k → T s M) :=
  rerootedDual (allShifts R (fun _ : Unit => q)) (root s) (freeze q F t)

theorem bounded {G : V s → Box d N → ℝ} (h : ∀ v, v ≠ root s → ∀ x, |G v x| ≤ 1)
    (q : Fin s → Box d N) (x : Box d N) (t : T s M) : |atom q G x t| ≤ 1 := by
  rw [atom,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun v hv => h v (mem_erase.mp hv).1 _)

theorem frozen {F : Fin k → V s → Box d N → ℝ}
    (hf : ∀ j v, v ≠ root s → ∀ x, |F j v x| ≤ 1)
    (q : Fin s → Box d N) (t : Fin k → T s M) (v : V s) (hv : v ≠ root s)
    (x : Box d N) : |freeze q F t v x| ≤ 1 := by
  rw [freeze,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hf j v hv _)

theorem inner (q : Fin s → Box d N) (h : R ≤ M) (F : Fin k → V s → Box d N → ℝ)
    (t : Fin k → T s M) (ht : safe R t) (x : Box d N) (z : T s R) :
    raw q F x (push (k:=k) h z + t) = atom q (freeze q F t) x z := by
  unfold raw atom freeze
  rw [prod_comm]
  refine prod_congr rfl fun v _ => prod_congr rfl fun j _ => ?_
  rw [delta_add q h z t ht,add_assoc]

theorem fixed_shift [NeZero M] (q : Fin s → Box d N) (h : R ≤ M)
    (F : Fin k → V s → Box d N → ℝ) (hf : ∀ j v, v ≠ root s → ∀ x, |F j v x| ≤ 1)
    (x : Box d N) (z : T s R) :
    |average (raw (M:=M) q F x) - average (fun t : Fin k → T s M =>
        atom q (freeze q F t) x z)| ≤ 4*s*k*(R:ℝ)/M := by
  let A := fun t : Fin k → T s M => raw q F x (push (k:=k) h z + t)
  let B := fun t : Fin k → T s M => atom q (freeze q F t) x z
  have he : average (raw (M:=M) q F x) - average B = average (fun t => A t - B t) := by
    rw [← average_add_left (push (k:=k) h z) (raw q F x)]
    simp only [average,A,sum_sub_distrib,sub_div]
  rw [he]
  apply (abs_average_le_average_abs _).trans
  refine le_trans (average_mono ?_) (loss_average s k R)
  intro t
  refine loss_bound R t (A t) (B t) ?_ (bounded (frozen hf q t) q x z)
    (fun ht => inner q h F t ht x z)
  unfold A raw
  rw [abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => bounded (hf j) q x _)

theorem averaged [NeZero M] [NeZero R] (q : Fin s → Box d N) (h : R ≤ M)
    (F : Fin k → V s → Box d N → ℝ) (hf : ∀ j v, v ≠ root s → ∀ x, |F j v x| ≤ 1)
    (x : Box d N) :
    |average (raw (M:=M) q F x) - average (fun t : Fin k → T s M =>
        shortTest R q F t x)| ≤ 4*s*k*(R:ℝ)/M := by
  let B := fun (t : Fin k → T s M) (z : T s R) => atom q (freeze q F t) x z
  have he : (fun t : Fin k → T s M => shortTest R q F t x) = fun t => average (B t) :=
    funext fun t => eval q (freeze q F t) x
  rw [he,average_comm B]
  have ha (c : ℝ) (f : T s R → ℝ) :
      c - average f = average (fun z => c - f z) := by
    have ht : average (fun z => c - f z) = average (fun _ : T s R => c) - average f := by
      simp only [average,sum_sub_distrib,sub_div]
    rw [ht,average_const]
  rw [ha]
  exact (abs_average_le_average_abs _).trans
    ((average_mono (fun z => fixed_shift q h F hf x z)).trans_eq (average_const _))

end Short

/-- Compress k tests at one fixed direction tuple into an average of single
tests at scale R, uniformly in the base point. The empty product is allowed. -/
theorem short_shift [NeZero M] [NeZero R] (q : Fin s → Box d N)
    (hRM : R ≤ M) (U : Fin k → Box d N → ℝ)
    (ht : ∀ j, U j ∈ tests M (fun _ : Unit => q)) :
    ∃ W : (Fin k → T s M) → Box d N → ℝ,
      (∀ t, W t ∈ tests R (fun _ : Unit => q)) ∧
      ∀ x, |(∏ j, U j x) - average (fun t => W t x)| ≤ 4 * s * k * (R:ℝ) / M := by
  choose F hf he using ht
  refine ⟨Short.shortTest R q F,fun t => ⟨Short.freeze q F t,Short.frozen hf q t,rfl⟩,?_⟩
  intro x
  simp only [he,Short.eval]
  rw [Short.independent (fun j => Short.atom (M:=M) q (F j) x)]
  exact Short.averaged q hRM F hf x

end Progressions.Dual
