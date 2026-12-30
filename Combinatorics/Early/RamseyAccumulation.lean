import Early.RamseyCount

/-! The initial accumulation in Theorem 3.7. With d the lower level,
S records the coordinates still to be decreased from d+1 to d.
The remainder has already removed every contribution counted in (6). -/

noncomputable section
open Finset
namespace Early.Ramsey
variable {r d : ℕ} {S : Finset (Fin r)} {F : State r → ℝ} {g : ℕ → ℝ}

def layer (d : ℕ) (S : Finset (Fin r)) : State r := fun i => d + mark S i

lemma active_layer (hd : 1 ≤ d) (S : Finset (Fin r)) : active (layer d S) = univ := by
  ext i
  simp only [mem_active,layer,mem_univ,iff_true]
  omega

lemma down_layer {i : Fin r} (hi : i ∈ S) : down (layer d S) i = layer d (S.erase i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [layer,hi]
  simp [layer,hj,mark]

lemma layer_payment (hd : 1 ≤ d) (hr : 2 ≤ r) (hu : 2 ≤ d ∨ 2 ≤ S.card) :
    payment g (layer d S) = 0 := by
  apply payment_none
  intro T _ i _ he
  have hh (l : Fin r) (hl : l ≠ i) : d + mark S l ≤ 1 := by
    change layer d S l ≤ 1
    rw [← he,branch,if_neg hl]
    exact mark_le_one _ _
  rcases hu with hu|hu
  · have h : (univ : Finset (Fin r)) ⊆ {i} := by
      intro l _
      apply mem_singleton.mpr
      by_contra hl
      have := hh l hl
      omega
    have ht := card_le_card h
    simp only [card_univ,Fintype.card_fin,card_singleton] at ht
    omega
  have h : S ⊆ {i} := by
    intro l hl
    apply mem_singleton.mpr
    by_contra hn
    have ht := hh l hn
    rw [mark_in hl] at ht
    omega
  have ht := card_le_card h
  rw [card_singleton] at ht
  omega

def layerBound (r n : ℕ) (B : ℝ) := fact n*(B+((r:ℝ)-2)*(partialE n-1))

lemma layerBound_next (r n : ℕ) (B : ℝ) :
    layerBound r (n+1) B = (n+1:ℝ)*layerBound r n B + (r:ℝ)-2 := by
  unfold layerBound
  rw [partialE_succ,fact_succ]
  have := fact_pos n
  field_simp
  ring

lemma layer_lower (h : Descends F g) (hr : 2 ≤ r) (hd : 1 ≤ d) {B : ℝ}
    (hB : B ≤ remainder F g (diag r d)) (h₁ : d = 1 → B = -((r:ℝ)-2))
    (S : Finset (Fin r)) :
    layerBound r S.card B ≤ remainder F g (layer d S) := by
  by_cases hs : S.card = 0
  · have he : layer d S = diag r d := by ext; simp [layer,mark,card_eq_zero.mp hs]
    rw [he,hs]
    simpa [layerBound,partialE] using hB
  by_cases hu : 2 ≤ d ∨ 2 ≤ S.card
  · have hm : 2 ≤ (active (layer d S)).card := by simpa [active_layer hd] using hr
    have hn (i) (hi : i ∈ S) :
        layerBound r (S.card-1) B ≤ remainder F g (down (layer d S) i) := by
      rw [down_layer hi,← card_erase_of_mem hi]
      exact layer_lower h hr hd hB h₁ (S.erase i)
    have hr' := h.remainder_step hm
    rw [active_layer hd,card_univ,Fintype.card_fin,layer_payment hd hr hu,add_zero] at hr'
    have ht := (sum_le_sum hn).trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => h.remainder_nonneg _))
    rw [sum_const,nsmul_eq_mul] at ht
    have he := layerBound_next r (S.card-1) B
    have hsp : 1 ≤ S.card := by omega
    rw [Nat.sub_add_cancel hsp,Nat.cast_sub hsp,Nat.cast_one,sub_add_cancel] at he
    linarith
  have he : S.card = 1 := by omega
  have hz : layerBound r S.card B = 0 := by
    rw [he,h₁ (by omega),layerBound,partialE]
    norm_num [sum_range_succ]
  rw [hz]
  exact h.remainder_nonneg _
termination_by S.card
decreasing_by rw [card_erase_of_mem hi]; omega

lemma layer_diagonal (h : Descends F g) (hr : 2 ≤ r) (hd : 1 ≤ d) {B : ℝ}
    (hB : B ≤ remainder F g (diag r d)) (h₁ : d = 1 → B = -((r:ℝ)-2)) :
    layerBound r r B ≤ remainder F g (diag r (d+1)) := by
  have he : layer d (univ : Finset (Fin r)) = diag r (d+1) := by
    ext; simp [layer]
  simpa only [he,card_univ,Fintype.card_fin] using layer_lower h hr hd hB h₁ univ

end Early.Ramsey
