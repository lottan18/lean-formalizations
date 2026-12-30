import Progressions.Axis
open Finset PrimeLattice.IndependentBases PrimeLattice.BoxDuals
open PrimeLattice.CoherentDensification
noncomputable section
namespace Progressions.Axis
variable {I X G V T : Type*} [Fintype I] [DecidableEq I] [Fintype X]
  [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G] [Fintype T]

theorem simultaneous (v : V) (s : T → V → G) (f : G → ℝ) (F : I → V → G → ℝ) :
    average (fun x => f x * ∏ i, rerootedDual s v (F i) x) =
      cubeForm (groupShift s) (tuple v f F) := by
  unfold rerootedDual cubeForm
  simp_rw [prod_average (fun i t => ∏ u ∈ univ.erase v,
    F i u (_ + (s t u - s t v))),← average_const_mul]
  rw [average_comm]
  congr 1
  funext t
  rw [← average_rooted_cube_eq _ (base v I)]
  simp only [tuple_product]

theorem grouped (v : V) (s : X → T → V → G) (f : G → ℝ) (F : I → V → G → ℝ) :
    average (fun x => f x * ∏ i, rerootedDual (fun p : X × T => s p.1 p.2) v (F i) x) =
      average (fun a : I → X =>
        cubeForm (fun t : I → T => fun u : I → V => ∑ i, s (a i) (t i) (u i))
          (tuple v f F)) := by
  rw [simultaneous]
  unfold cubeForm
  let e := (Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => T)).symm
  rw [← average_equiv e,average_prod_type]
  rfl

end Progressions.Axis

namespace Progressions.Dual
open GCS Model Axis
variable {I A : Type} [Fintype I] [DecidableEq I] {s M d N : ℕ} [NeZero N]

def joint (M : ℕ) (q : A → Fin s → Box d N) (a : I → A) (t : I → T s M) (u : I → V s) :=
  ∑ i, shifts M q (a i) (t i) (u i)

theorem joint_gcs (q : A → Fin s → Box d N) (a : I → A)
    (F : (I → V s) → Box d N → ℝ) :
    |cubeForm (joint M q a) F| ≤ ∏ u, cubeNorm (joint M q a) (F u) := by
  let D := fun y : I × Fin s → Fin M => ∑ i, offset (q (a i)) (fun j => y (i,j))
  exact gcs_equiv D (Equiv.curry _ _ Bool) (Equiv.curry _ _ (Bool → Fin M))
    (joint M q a) (fun _ _ => rfl) F

variable [NeZero M]

theorem other_norm (q : A → Fin s → Box d N) (a : I → A) (f : Box d N → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    cubeNorm (joint M q a) f ≤ 1 := by
  rw [← cubeNorm_one (joint M q a)]
  exact cubeNorm_mono_abs _ _ _ hf

theorem product_bound (q : A → Fin s → Box d N) (a : I → A)
    (f : Box d N → ℝ) (F : I → V s → Box d N → ℝ)
    (hf : ∀ i u, u ≠ root s → ∀ x, |F i u x| ≤ 1) :
    |cubeForm (joint M q a) (tuple (root s) f F)| ≤ cubeNorm (joint M q a) f := by
  apply (joint_gcs q a _).trans
  rw [← mul_prod_erase _ _ (mem_univ (Axis.base (root s) I)),tuple_base]
  exact mul_le_of_le_one_right (cubeNorm_nonneg _ _) <| prod_le_one
    (fun _ _ => cubeNorm_nonneg _ _) fun u hu => other_norm _ _ _
      (tuple_bound (root s) f F hf u (mem_erase.mp hu).1)

end Progressions.Dual
