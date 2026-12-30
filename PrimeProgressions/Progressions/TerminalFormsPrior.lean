import Progressions.TerminalFormsRect
import Progressions.TerminalFormsFinite

/-! Transfer all previous parameters to the left summand of a fresh
finite variable set, preserving their degrees and coefficient bounds. -/
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Progressions
open PET
variable {σ τ : Type} {n s j d D V : ℕ} {q : MvPolynomial σ ℤ}

lemma Rect.Bound.of_rename {f : σ → τ} (hf : Function.Injective f)
    (h : Rect.Bound D V (MvPolynomial.rename f q)) : Rect.Bound D V q := by
  refine ⟨Finset.sup_le fun m hm => ?_,fun m => ?_⟩
  · have ht : m.mapDomain f ∈ (MvPolynomial.rename f q).support := by
      rw [mem_support_iff,coeff_rename_mapDomain f hf]
      exact mem_support_iff.mp hm
    have he := (le_totalDegree ht).trans h.degree
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at he
    exact he
  · rw [← coeff_rename_mapDomain f hf q m]
    exact h.coeff _

theorem PET.Good.degree {q : Fin d → R} (h : PET.Good n q) (i : Fin d) :
    (q i).totalDegree ≤ n := by
  refine Finset.sup_le fun m hm => ?_
  have hu := (h i m (mem_support_iff.mp hm)).1
  have hs : m.support ⊆ range n :=
    fun a ha => mem_range.mpr (hu a (Finsupp.mem_support_iff.mp ha)).1
  change (∑ a ∈ m.support, m a) ≤ n
  have he := sum_congr (s₁:=m.support) rfl
    (g:=fun _ => 1) (fun a ha => (hu a (Finsupp.mem_support_iff.mp ha)).2)
  rw [he]
  simpa using card_le_card hs

namespace Terminal.Forms

def encode (n s j : ℕ) : AllVars n s j → ℕ :=
  Sum.elim Fin.val (fun b => n + (Fintype.equivFin (Variables s j) b).val)

lemma encode_injective : Function.Injective (encode n s j) := by
  rintro (a|a) (b|b) he <;> simp only [encode,Sum.elim_inl,Sum.elim_inr] at he
  · rw [Fin.ext he]
  · omega
  · omega
  · rw [(Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel he))]

theorem rename_prior (n s j : ℕ) (q : R) :
    rename (encode n s j) (prior n s j q) = cut n q := by
  have he : (rename (encode n s j)).toRingHom.comp (prior n s j) = cut n := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [cut,prior]
    · intro k; by_cases hk : k < n <;> simp [cut,prior,hk,encode]
  exact DFunLike.congr_fun he q

theorem prior_bound {q : R} (h : Rect.Bound D V q) (hc : cut n q = q) (s j : ℕ) :
    Rect.Bound D V (prior n s j q) := by
  apply Rect.Bound.of_rename encode_injective
  rw [rename_prior,hc]
  exact h

end Terminal.Forms
end Progressions
