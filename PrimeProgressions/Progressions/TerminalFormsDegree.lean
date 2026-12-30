import Progressions.TerminalFormsPrior
import Progressions.PETHeight

/-! A Taylor shift by one fresh parameter preserves the upper bound
on the total degree in the main variable and all the parameters together. -/
open Finset Polynomial PrimeLattice
open scoped Classical
noncomputable section
namespace Progressions.Reference
open PET
variable {ι : Type} {d k W D n J s j : ℕ} {P : Family d k} {p : ι → Y d}

/-- The coefficient of y^l has total degree at most D-l in the PET parameters. -/
def Graded (D : ℕ) (q : Polynomial R) := ∀ l, (q.coeff l).totalDegree ≤ D-l

lemma Graded.sub {q q' : Polynomial R} (h : Graded D q) (h' : Graded D q') :
    Graded D (q-q') := by
  intro l
  rw [coeff_sub]
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (h l) (h' l))

lemma Graded.shift {q : Polynomial R} (h : Graded D q) (hd : q.natDegree ≤ D) (a : ℕ) :
    Graded D (taylor (MvPolynomial.X a) q) := by
  intro l
  rw [taylor_coeff,eval_eq_sum_range]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro r _
  rw [hasseDeriv_coeff]
  by_cases hr : r + l ≤ D
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    apply (add_le_add (MvPolynomial.totalDegree_mul _ _) (MvPolynomial.totalDegree_pow _ _)).trans
    have hz : ((↑((r+l).choose l) : R)).totalDegree = 0 := by
      rw [← map_natCast (MvPolynomial.C : ℤ →+* R),MvPolynomial.totalDegree_C]
    rw [hz,MvPolynomial.totalDegree_X,mul_one]
    have := h (r+l)
    omega
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (not_le.mp hr)),mul_zero,zero_mul]
  simp

theorem History.graded (h : History P W n p) (hw : 0 < W) :
    ∀ x i, Graded (commonPolynomialDegree P) (p x i) := by
  induction h with
  | start =>
    intro x i l
    rw [initial,coeff_map,MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  | extend _ _ ih => exact ih
  | @step n ι κ p h a f ih =>
    intro x i
    have hd := h.control hw
    exact ((ih (f x).1 i).sub (ih a i)).shift
      ((hd (f x).1 i).sub (hd a i)).degree _

theorem History.coeff_bound (h : History P W n p) (hw : 1 < W)
    (hs : Scoped n p) (hn : n ≤ J) (s j : ℕ) (r x : ι) (i : Fin d) (l : ℕ) :
    Rect.Bound (commonPolynomialDegree P - l) (W ^ exponent P J)
      (Terminal.Forms.prior n s j ((projected p i r x).coeff l)) := by
  refine Terminal.Forms.prior_bound ⟨?_,?_⟩ ?_ _ _
  · exact ((h.graded (by omega) x i).sub (h.graded (by omega) r i)) l
  · have ht := h.control (by omega)
    exact (((ht x i).sub (ht r i)).coeff l).mono
      ((Nat.mul_le_mul_left 2 (bound_grow P hn)).trans (bound_le_power P J hw))
  rw [← coeff_map,Terminal.Forms.cut_project hs]

end Progressions.Reference
