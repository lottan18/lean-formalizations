import OddPowers.VMVTBroadClasses
import OddPowers.VMVTBroadPointwise

/-! Broad–narrow induction at one scale. -/

noncomputable section
open Finset
namespace OddPowers.VMVT.Broad

variable {Ω : Type} [Fintype Ω] {t : ℕ → ℕ} {w : Ω → ℝ} {f : ℕ → Ω → ℂ}
    {S T A B : Finset ℕ} {μ : ℕ → ℝ} {p d l H a b n i j : ℕ} {E L : ℝ}

lemma step (hp : p.Prime) (hd : 1 ≤ d) (hl : l ≤ d)
    {u M : ℝ} (hu : 1 < u) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hr : Rescale p d) (h0 : Linear p d H L)
    (hm : Mixed p d l (H+1) b (M / (p:ℝ)^(b * (power d + 1)))) :
    Linear p d (H+1) (u ^ power d * L + coeff p (power d) (power l) u * (p:ℝ)^2 * M) := by
  intro Ω _ t w f S μ E hw hμ hE hR hB
  let V := fun i => cut p t S i
  have hμ' := mass_nn hμ S
  have ha : ∑ i ∈ range p, energy d w f (V i) ≤ L * E * mass μ S ^ tri d := by
    have he (i) : energy d w f (V i) ≤ L * E * mass μ (V i) ^ tri d := by
      have hi : V i ⊆ S := sub _ _ _ _
      obtain ⟨t',hf,hg⟩ := hr (a:=1) (H:=H+1) (by decide) (by omega)
        (hR.mono hi) (hB.mono hi) (ball_one p t S i)
      exact h0 t' w f (V i) μ E hw hμ hE hf hg
    refine (sum_le_sum (s:=range p) fun i _ => he i).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (mass_pow hp.pos t S hμ (tri_pos hd)) (by positivity)

  have hb : ∑ i ∈ range p, ∑ j ∈ (range p).erase i, mix d l w f (V i) (V j) ≤
      (p:ℝ)^2 * (M * E * mass μ S ^ tri d) := by
    have hi (i : ℕ) :
        ∑ j ∈ (range p).erase i, mix d l w f (V i) (V j) ≤
          (p:ℝ) * (M * E * mass μ S ^ tri d) := by
      refine (card_max (s:=(range p).erase i) (g:=fun j => mix d l w f (V i) (V j))
        (fun j hj => separated_bound hp hl hM hm hw hμ hE hR hB (mem_erase.mp hj).1.symm)).trans ?_
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (show ((range p).erase i).card ≤ (range p).card from card_erase_le).trans_eq (card_range _)) (by positivity)
    have hv := card_max (s:=range p) (g:=fun i =>
      ∑ j ∈ (range p).erase i, mix d l w f (V i) (V j)) (fun i _ => hi i)
    rw [card_range,← mul_assoc,← sq] at hv
    exact hv
  have hu' : 0 < u := by linarith
  have he := (broad_narrow hp.two_le hl hu hw t S f).trans (add_le_add
    (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (coeff_nn _ _ _ hu)))
  exact he.trans_eq (by ring)

end OddPowers.VMVT.Broad
end
