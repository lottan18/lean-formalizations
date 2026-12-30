import Early.SumProductEightBound
import Early.SumProductRational
import Early.SumProductInverse

/-! Sections 2.2 and 3. Combining the inverse theorems with the sumset
estimates. Our positive integers are naturals subject to 0 < a.
We use the structural alternatives alone, without the lengths from
Freiman's two theorems. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

variable {A : Finset ℕ} {k m n : ℕ}

@[simp] theorem castA_card (A : Finset ℕ) : (castA A).card = A.card :=
  card_image_of_injective _ Nat.cast_injective

@[simp] theorem castA_add_card (A : Finset ℕ) :
    (castA A + castA A).card = (A+A).card := by
  have he : castA (A+A) = castA A + castA A :=
    image_add (Nat.castAddMonoidHom ℚ) (s := A) (t := A)
  rw [←he,castA_card]

theorem OneGP.count (h : OneGP A) : 2*(A+A).card = A.card^2+A.card := by
  obtain ⟨x,r,hx,hr,n,hs⟩ := h
  have hu : castA A ⊆ geometric x (r:ℚ) n := hs
  have ht : castA A ⊆ geometric x (Rat.cast r : ℚ) n := by simpa using hu
  simpa using (lemma_2_4_positive hr hx.ne' ht).count

theorem corollary_2_5 (hp : ∀ a ∈ A, 0 < a)
    (h : (A*A).card ≤ 3*A.card-4) : 2*(A+A).card = A.card^2+A.card := by
  by_cases hk : 3 ≤ A.card
  · exact (inverse_small hp hk h).count
  have hu := sum_upper A
  by_cases he : A.card=0
  · rw [he] at hu ⊢
    norm_num at hu ⊢
    omega
  have hn := card_pos.mp (show 0 < A.card by omega)
  have hl := cauchy_davenport_add_of_linearOrder_isCancelAdd hn hn
  rcases show A.card = 1 ∨ A.card = 2 by omega with h|h <;>
    rw [h] at hu hl ⊢ <;> linarith only [hu,hl]

def score (A : Finset ℕ) := max (A+A).card (A*A).card

theorem score_lower (hp : ∀ a ∈ A, 0 < a) : 3*A.card-3 ≤ score A := by
  unfold score
  by_cases h : (A*A).card ≤ 3*A.card-4
  · have ht := corollary_2_5 hp h
    apply le_max_of_le_left
    by_cases hk : 3 ≤ A.card
    · have hg : 3*A.card ≤ (A+A).card+3 := by nlinarith
      omega
    · interval_cases hA : A.card <;> norm_num at ht ⊢ <;> omega
  · omega

theorem TwoGP.lower (h : TwoGP A) (hk : 8 ≤ A.card) :
    3*A.card-2 ≤ (A+A).card := by
  obtain ⟨x,y,r,hx,hy,hr,m,n,_,_,_,he⟩ := h
  have h₀ : castA A = geometric x (Rat.cast r : ℚ) m ∪ geometric y (Rat.cast r : ℚ) n := by
    rw [Rat.cast_id]
    exact he
  have hc : (geometric x (Rat.cast r : ℚ) m ∪ geometric y (Rat.cast r : ℚ) n).card = A.card :=
    h₀ ▸ castA_card A
  have hu : 3*A.card ≤ (A+A).card + 2 := by
    by_cases ht : r = 2
    · have h₂ : 2 ≤ (Rat.cast r : ℚ) := by simp [ht]
      by_cases hs : A.card=8
      · have hl := lemma_3_9 hx hy h₂ (hc.trans hs)
        dsimp only at hl
        rw [←h₀,castA_add_card] at hl
        omega
      · have hl := lemma_3_8 hx hy h₂ (by omega) hc
        dsimp only at hl
        rw [←h₀,castA_add_card] at hl
        have h₉ : 9 ≤ A.card := by omega
        nlinarith
    · have hl := theorem_3_3_rational hr ht hx hy (by omega) hc
      dsimp only at hl
      rw [←h₀,castA_add_card] at hl
      split at hl <;> nlinarith
  omega

theorem score_lower_eight (hp : ∀ a ∈ A, 0 < a) (hk : 8 ≤ A.card) :
    3*A.card-2 ≤ score A := by
  unfold score
  by_cases h : (A*A).card ≤ 3*A.card-3
  · apply le_max_of_le_left
    rcases inverse_three hp (by omega) h with h|h
    · have hg : 3*A.card ≤ (A+A).card+2 := by nlinarith [h.count]
      omega
    · exact h.lower hk
  · omega

end Early.SumProduct
