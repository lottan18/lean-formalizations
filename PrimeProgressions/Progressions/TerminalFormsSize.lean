import Progressions.TerminalFormsFaces
import Progressions.TerminalFormsBound

/-! Number of forms and of independent variables in the terminal systems. -/
open Finset PrimeLattice
open scoped Classical
noncomputable section
namespace Progressions.Terminal.Forms
open PET Reference Progressions.Dual
variable {ι : Type} {d k W n J K s j : ℕ} {P : Family d k} {p : ι → Y d}
  {u t : Finset ι} {r : ι}

def parameters (J K : ℕ) := J + (2 + K*2)
def count (K : ℕ) := K + 2^K + 2 * (2^K * K + K * 2^K)

theorem card_variables (hn : n ≤ J) (hk : s ≤ K) (hj : j ≤ 2) :
    Fintype.card (AllVars n s j) ≤ parameters J K := by
  simp [AllVars,Variables,parameters]
  omega

theorem card_corners (hk : s ≤ K) (γ : Fin s) :
    Fintype.card ↥(corners (univ.erase γ)) ≤ 2^K := by
  rw [Fintype.card_coe]
  exact (card_le_univ _).trans (by
    simpa [V,Fintype.card_fun] using Nat.pow_le_pow_right (n:=2) (by decide) hk)

theorem card_index (hu : t.card ≤ K) (hk : s ≤ K) (hj : j ≤ 2) :
    Fintype.card (Index u t s j) ≤ count K := by
  have hv : Fintype.card (V s) ≤ 2^K := by
    simpa [V,Fintype.card_fun] using Nat.pow_le_pow_right (n:=2) (by decide) hk
  have hf : Fintype.card (Faces s) ≤ K * 2^K := by
    unfold Faces
    rw [Fintype.card_sigma]
    exact (sum_le_sum (fun γ _ => card_corners hk γ)).trans
      (by simpa using Nat.mul_le_mul_right (2^K) hk)
  have ht : Fintype.card ↥(t \ u) ≤ K := by
    rw [Fintype.card_coe]
    exact (card_le_card sdiff_subset).trans hu
  unfold count Index Inner
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin]
  exact add_le_add (hv.trans (Nat.le_add_left _ _))
    (Nat.mul_le_mul hj (add_le_add (Nat.mul_le_mul hv ht) hf))

variable (h : History P W n p) (hw : 1 < W) (hs : Scoped n p) (hn : n ≤ J)
  (ht : t.card ≤ K) (hu : TerminalData u t p r) (e : Labels u r s)
include ht hu e

theorem labels_le : s ≤ K := by
  have hc := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_coe] at hc
  rw [hc]
  exact (card_le_card (erase_subset _ _)).trans ((card_le_card hu.subset).trans ht)

include h hw hs hn

theorem list_good (j : ℕ) :
    Rect.Good (commonPolynomialDegree P + 1) (W ^ power P J K) (list (t:=t) (j:=j) n p e) :=
  ⟨fun x i => full_bound h hw hs hn (labels_le ht hu e) r (active e) (slot e x) i,
   fun _ _ hne => list_varies e hu hs hne⟩

theorem face_good (γ : Fin s) :
    Rect.Good (commonPolynomialDegree P + 1) (W ^ power P J K) (faceList n t p e γ) :=
  ⟨fun x => (list_good h hw hs hn ht hu e 1).bound (faceIndex u t γ x),
    fun _ _ hne => faceList_varies p e hu hs γ hne⟩

end Progressions.Terminal.Forms
