import Progressions.TerminalFormsDegree
import Progressions.TerminalFormsIndex

/-! Uniform coefficient and degree bounds for the full lists of terminal forms.
The bounds depend on the input polynomials and the PET budgets J and K. -/
open Finset Polynomial PrimeLattice
open scoped Classical
noncomputable section
namespace Progressions.Terminal.Forms
open PET Reference
variable {σ ι : Type} {d k W D V n J K s j : ℕ} {P : Family d k} {p : ι → Y d}

lemma mul_linear {q : MvPolynomial σ ℤ} (h : Rect.Bound D V q)
    (t : Option (Fin j)) (f : Fin j → σ) (g : Fin s → σ) :
    Rect.Bound (D+1) ((s+1)*V)
      (q * (loc t (fun b => MvPolynomial.X (f b)) - ∑ γ, MvPolynomial.X (g γ))) := by
  have hy : Rect.Bound (D+1) V (q * loc t (fun b => MvPolynomial.X (f b))) := by
    cases t with
    | none =>
      simp only [loc,Option.elim_none,mul_zero]
      exact Rect.Bound.zero _ _
    | some b => exact h.mul_X (f b)
  rw [mul_sub,Finset.mul_sum,add_mul,one_mul,add_comm (s*V)]
  apply hy.sub
  simpa only [card_univ,Fintype.card_fin] using
    (Rect.Bound.sum (f:=fun γ => q * MvPolynomial.X (g γ)) (s:=univ)
      (fun γ _ => h.mul_X (g γ)))

lemma mul_linear_pow {q : MvPolynomial σ ℤ} (h : Rect.Bound D V q)
    (t : Option (Fin j)) (f : Fin j → σ) (g : Fin s → σ) (l : ℕ) :
    Rect.Bound (D+l) ((s+1)^l*V)
      (q * (loc t (fun b => MvPolynomial.X (f b)) - ∑ γ, MvPolynomial.X (g γ)) ^ l) := by
  induction l with
  | zero => simpa
  | succ l ih =>
    rw [pow_succ' (s+1),mul_assoc (s+1),← Nat.add_assoc,pow_succ (loc t _ - _),← mul_assoc q]
    exact mul_linear ih t f g

def allowance (D K : ℕ) := K + (D+1)*(K+1)^D

def power (P : Family d k) (J K : ℕ) :=
  allowance (commonPolynomialDegree P) K + Reference.exponent P J

lemma allowance_le (hw : 1 < W) (P : Family d k) (J K : ℕ) :
    allowance (commonPolynomialDegree P) K * W ^ Reference.exponent P J ≤ W ^ power P J K := by
  rw [power,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hw).le

lemma base_le (hw : 1 < W) (P : Family d k) (J K : ℕ) :
    W ^ Reference.exponent P J ≤ W ^ power P J K :=
  Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)

theorem full_bound (h : History P W n p) (hw : 1 < W)
    (hs : Scoped n p) (hn : n ≤ J) (hk : s ≤ K) (r : ι) (a : Fin s → ι)
    (v : Slot ι s j) (i : Fin d) :
    Rect.Bound (commonPolynomialDegree P + 1) (W ^ power P J K) (full n p r a v i) := by
  let E := commonPolynomialDegree P
  let A := W ^ Reference.exponent P J
  have hc := h.coeff_bound hw hs hn s j
  apply Rect.Bound.mono _ le_rfl (allowance_le hw P J K)
  rw [allowance,add_mul,mul_assoc (E+1)]
  unfold full expr
  apply Rect.Bound.add
  · apply Rect.Bound.mono (D:=E+1) (V:= (univ : Finset (Fin s)).card * A) _
      le_rfl (Nat.mul_le_mul_right _ (by simpa using hk))
    apply Rect.Bound.sum
    intro γ _
    exact ((hc r (a γ) i 1).mono (Nat.sub_le _ _) le_rfl).mul_X _
  · have ht := h.control (by omega)
    have hd : (projected p i r v.node).natDegree ≤ E :=
      ((ht v.node i).sub (ht r i)).degree
    rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
    apply Rect.Bound.mono (D:=E+1) (V:=(range (E+1)).card * ((K+1)^E*A)) _
      le_rfl (by rw [card_range])
    apply Rect.Bound.sum
    intro l hl
    have hl' : l ≤ E := Nat.le_of_lt_succ (mem_range.mp hl)
    exact (mul_linear_pow (hc r v.node i l) v.copy (fun b => Sum.inr (Sum.inl b))
      (fun γ => Sum.inr (Sum.inr (γ,v.bits γ))) l).mono
      (by rw [Nat.sub_add_cancel hl'];exact Nat.le_succ _)
      (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.succ_le_succ hk) l).trans
        (Nat.pow_le_pow_right (by omega) hl')))

end Progressions.Terminal.Forms
