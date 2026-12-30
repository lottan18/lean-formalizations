import OddPowers.VMVTBroadSlices
import Mathlib.Tactic.FieldSimp

/-! A pointwise broad–narrow inequality. The largest term alone pays for
the narrow part. Otherwise another term is a fixed fraction of it. -/

noncomputable section
open Finset
namespace OddPowers.VMVT.Broad

variable {Ω : Type} [Fintype Ω] {t : ℕ → ℕ} {w : Ω → ℝ} {f : ℕ → Ω → ℂ}
    {S T A B : Finset ℕ} {μ : ℕ → ℝ} {p d l H a b n i j : ℕ} {E L : ℝ}

def coeff (p Q q : ℕ) (u : ℝ) := (p:ℝ)^Q * ((p:ℝ)/(u-1))^(Q-q)

lemma coeff_nn (p Q q) {u : ℝ} (hu : 1 < u) : 0 ≤ coeff p Q q u := by
  unfold coeff
  have := sub_pos.mpr hu
  positivity

lemma split_power {u : ℝ} (hu : 1 < u) (hp : 2 ≤ p)
    {Q q : ℕ} (hle : q ≤ Q) (g : ℕ → ℝ) (hg : ∀ z, 0 ≤ g z)
    {s : ℝ} (hs : 0 ≤ s) (hsg : s ≤ ∑ z ∈ range p, g z) :
    s^Q ≤ u^Q * (∑ z ∈ range p, (g z)^Q) +
      coeff p Q q u * ∑ i ∈ range p, ∑ j ∈ (range p).erase i, (g i)^q * (g j)^(Q-q) := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image (range p) g ⟨0,mem_range.mpr (by omega)⟩
  have hc := coeff_nn p Q q hu
  have ht : 0 < u := by linarith
  have hm (z) := pow_nonneg (hg z) Q
  have hpair (z y) := mul_nonneg (pow_nonneg (hg z) q) (pow_nonneg (hg y) (Q-q))
  by_cases hh : s ≤ u * g i
  · have h₁ := pow_le_pow_left₀ hs hh Q
    rw [mul_pow] at h₁
    exact h₁.trans ((mul_le_mul_of_nonneg_left (single_le_sum (fun z _ => hm z) hi)
      (pow_nonneg ht.le Q)).trans (le_add_of_nonneg_right
        (mul_nonneg hc (sum_nonneg fun a _ => sum_nonneg fun b _ => hpair a b))))
  have hn : ((range p).erase i).Nonempty := card_pos.mp
    (by rw [card_erase_of_mem hi,card_range]; omega)
  obtain ⟨j,hj,hmax'⟩ := exists_max_image _ g hn
  have he := card_max hmax'
  have hb := he.trans (mul_le_mul_of_nonneg_right
    (show (((range p).erase i).card:ℝ) ≤ (p:ℝ) by
      exact_mod_cast (show ((range p).erase i).card ≤ (range p).card from card_erase_le).trans_eq (card_range _)) (hg _))
  have hij : g i ≤ (p:ℝ)/(u-1) * g j := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hu)]
    linarith [sum_erase_add _ g hi]

  have hs' := hsg.trans (card_max hmax)
  rw [card_range] at hs'
  refine le_trans (pow_le_pow_left₀ hs hs' Q) (le_add_of_nonneg_of_le
    (mul_nonneg (pow_nonneg ht.le Q) (sum_nonneg fun z _ => hm z)) ?_)
  rw [mul_pow]
  calc
    _ = (p:ℝ)^Q * ((g i)^q * (g i)^(Q-q)) := by rw [← pow_add,Nat.add_sub_of_le hle]
    _ ≤ (p:ℝ)^Q * ((g i)^q * ((p:ℝ)/(u-1)*g j)^(Q-q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hg i) hij _) (pow_nonneg (hg i) _)) (by positivity)
    _ = coeff p Q q u * ((g i)^q * (g j)^(Q-q)) := by rw [mul_pow]; unfold coeff; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((single_le_sum (s:=(range p).erase i) (fun y _ => hpair i y) hj).trans
        (single_le_sum (fun a _ => sum_nonneg fun b _ => hpair a b) hi)) hc

lemma broad_narrow (hp : 2 ≤ p) (hl : l ≤ d) {u : ℝ} (hu : 1 < u)
    (hw : ∀ x, 0 ≤ w x) (t : ℕ → ℕ) (S : Finset ℕ) (f : ℕ → Ω → ℂ) :
    energy d w f S ≤ u ^ power d * (∑ i ∈ range p, energy d w f (cut p t S i)) +
      coeff p (power d) (power l) u *
        ∑ i ∈ range p, ∑ j ∈ (range p).erase i, mix d l w f (cut p t S i) (cut p t S j) := by
  let g (i : ℕ) (x : Ω) := ‖signal f (cut p t S i) x‖
  let R (i j : ℕ) (x : Ω) := w x * (g i x ^ power l * g j x ^ (power d - power l))
  have hb : ∑ i ∈ range p, ∑ j ∈ (range p).erase i, mix d l w f (cut p t S i) (cut p t S j)
      = ∑ x, ∑ i ∈ range p, ∑ j ∈ (range p).erase i, R i j x := by
    conv => rhs; rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    exact sum_comm
  have ha : ∑ i ∈ range p, energy d w f (cut p t S i)
      = ∑ x, ∑ i ∈ range p, w x * g i x ^ power d := sum_comm
  rw [ha,hb,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  dsimp only [R]
  simp_rw [← mul_sum]
  have hs := split_power hu hp (power_mono hl) (fun i => g i x)
    (fun _ => norm_nonneg _) (norm_nonneg _) (signal_le (show 0 < p by omega) t S f x)
  simp_rw [← mul_sum] at hs
  exact (mul_le_mul_of_nonneg_left hs (hw x)).trans_eq (by ring)

end OddPowers.VMVT.Broad
end
