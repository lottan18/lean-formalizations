import Progressions.Leading
import Progressions.Lift
open Finset
noncomputable section
namespace Progressions.PET
variable {d n : ℕ}
open Polynomial
variable {ι κ : Type} {k W : ℕ}

def System (n : ℕ) (p : ι → Y d) :=
  ∀ i j, Invariant n (p i - p j)

def initial (P : Family d k) (W : ℕ) (j : Fin k) : Y d :=
  fun i => (rescale W (P j i)).map MvPolynomial.C

theorem initial_coeff (P : Family d k) (a b : Fin k) (i : Fin d) (l : ℕ) :
    ((initial P W a - initial P W b) i).coeff (l+1) =
      MvPolynomial.C ((P a i-P b i).coeff (l+1) * (W:ℤ)^l) := by
  simp only [Pi.sub_apply,initial,rescale,coeff_sub,coeff_map,coeff_mul_X,comp_C_mul_X_coeff,
    coeff_divX,sub_mul,map_sub]

theorem start (P : Family d k) (hP : generalPosition P) (hw : 0 < W) :
    System 0 (initial P W) := by
  intro a b l hl i m hm
  have hab : a ≠ b := by
    rintro rfl
    simp at hm
  cases l with
  | zero =>
    simp [initial,coeff_zero_eq_eval_zero] at hm
  | succ l =>
    have hW : (W:ℤ)^l ≠ 0 := by positivity
    dsimp only at hm ⊢
    rw [initial_coeff,MvPolynomial.coeff_C] at hm
    split_ifs at hm with he
    · subst m
      have ht : (P a i - P b i).natDegree ≤ l+1 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro u hu
        obtain _|u := u
        · omega
        have hz := coeff_eq_zero_of_natDegree_lt ((hl i).trans_lt hu)
        rw [initial_coeff] at hz
        have hz' := MvPolynomial.C_injective ℕ ℤ (hz.trans (map_zero _).symm)
        exact (mul_eq_zero.mp hz').resolve_right (by positivity)
      have hd := degree_eq_of_le_of_coeff_ne_zero
        (natDegree_le_iff_degree_le.mp ht) (left_ne_zero_of_mul hm)
      refine ⟨fun j hj => (hj (by simp)).elim,fun j => ?_⟩
      rw [initial_coeff,MvPolynomial.coeff_C,if_pos rfl]
      exact mul_ne_zero (coeff_ne_zero_of_eq_degree ((hP a b hab j i).trans hd)) hW
    · exact (hm rfl).elim

theorem Invariant.neg {p : Y d} (h : Invariant n p) : Invariant n (-p) := by
  intro l hl i m hm
  simp only [Pi.neg_apply,natDegree_neg] at hl
  simp only [Pi.neg_apply,coeff_neg,MvPolynomial.coeff_neg,ne_eq,neg_eq_zero] at hm ⊢
  exact h l hl i m hm

/-- Translate by the pivot, double, and pass to any subfamily. Constants
need only one copy, since their Taylor shift is the identity. -/
def double (n : ℕ) (p : ι → Y d) (a : ι) (f : κ → ι × Bool) (x : κ) : Y d :=
  shift (if (f x).2 then n+1 else n) (p (f x).1 - p a)

theorem System.double_step {p : ι → Y d} (h : System n p) (a : ι) (f : κ → ι × Bool) :
    System (n+2) (double n p a f) := by
  have hs (i j : ι) : Invariant n ((p i - p a) - (p j - p a)) := by
    rw [sub_sub_sub_cancel_right]
    exact h i j
  intro i j
  unfold double
  cases h1 : (f i).2 <;> cases h2 : (f j).2 <;> simp only [Bool.false_eq_true,if_false,if_true]
  · exact shift_same (hs _ _) _
  · exact cross (hs _ _) (h _ _)
  · rw [← neg_sub]
    exact (cross (hs _ _) (h _ _)).neg
  · exact shift_same (hs _ _) _

theorem System.terminal {p : ι → Y d} (h : System n p) (a b : ι)
    (hle : ∀ i, ((p a - p b) i).natDegree ≤ 1) :
    Good n (fun i => ((p a - p b) i).coeff 1) := h _ _ 1 hle

end Progressions.PET
