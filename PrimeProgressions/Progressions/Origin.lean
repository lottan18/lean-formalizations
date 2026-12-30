import Progressions.Retained
open Polynomial Finset
noncomputable section
namespace Progressions.PET
variable {ι : Type} {d n k W : ℕ} {i : Fin d} {s t : Finset ι}

abbrev atOrigin : R →+* ℤ := MvPolynomial.eval (fun _ : ℕ => (0 : ℤ))
def Based (p : ι → Y d) := ∀ x j, atOrigin ((p x j).eval 0) = 0

theorem origin_shift (q : Polynomial R) (n : ℕ) :
    atOrigin ((taylor (MvPolynomial.X n) q).eval 0) = atOrigin (q.eval 0) := by
  rw [taylor_eval,zero_add,← eval_map_apply,← eval_map_apply]
  simp [atOrigin]

theorem Based.step {p : ι → Y d} (h : Based p) (n : ℕ) (a : ι) :
    Based (double n p a id) := by
  intro x j
  simp only [double,id_eq,shift,origin_shift,Pi.sub_apply,eval_sub,map_sub,h x.1 j,h a j,sub_zero]

theorem based_start (P : Family d k) (W : ℕ) : Based (initial P W) := by
  intro x j
  simp [initial]

theorem unique_start (P : Family d k) (hz : Vanishes P) (hg : generalPosition P)
    (hi : Function.Injective P) (hw : 0 < W) :
    UniqueAt univ (initial P W) := by
  intro j x _ y _ he
  apply initial_separated P hz hg hi hw j x x y
  · simp [projected]
  · change initial P W x j = initial P W y j at he
    simp [projected,he]
  change initial P W x j = initial P W y j at he
  simp [projected,he]

/-- Nonconstant in the combined parameters and y, including a polynomial
that is stationary in y but depends nontrivially on past parameters. -/
def Varies (p : Polynomial R) : Prop :=
  ∀ z : ℤ, p ≠ C (MvPolynomial.C z)

theorem varies_of_origin {q : Polynomial R} (h : atOrigin (q.eval 0) = 0)
    (hn : q ≠ 0) : Varies q := by
  rintro z rfl
  simp [atOrigin] at h
  exact hn (by simp [h])

theorem UniqueAt.varies {p : ι → Y d} (hu : UniqueAt t p) (hb : Based p)
    {x y : ι} (hx : x ∈ t) (hy : y ∈ t) (hxy : x ≠ y) (i : Fin d) :
    Varies (projected p i y x) := by
  apply varies_of_origin
  · simp only [projected,Pi.sub_apply,eval_sub,map_sub,hb x i,hb y i,sub_zero]
  exact sub_ne_zero.mpr (fun he => hxy (hu i hx hy he))

end Progressions.PET
