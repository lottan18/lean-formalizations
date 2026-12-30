import OddPowers.VMVTHolderProducts

/-! The two Hölder steps in the degree induction. The passage
from linear to mixed uses exponents proportional to the moment
orders. For the interpolation step the weights are 1 and d−l. -/
noncomputable section
open Finset
namespace OddPowers.VMVT

theorem mixed_linear {p d l H b : ℕ} {L : ℝ} (hl : l ≤ d) (hd : 1 ≤ d)
    (hL : 0 ≤ L) (h : Linear p d H L) : Mixed p d l H b L := by
  intro Ω _ t w f A B μ E hw hμ he hr hb _ _ _
  have hA := h t w f A μ E hw hμ he (hr.mono subset_union_left) (hb.mono subset_union_left)
  have hB := h t w f B μ E hw hμ he (hr.mono subset_union_right) (hb.mono subset_union_right)
  rw [Holder.energy_as d w f A B] at hA
  rw [Holder.energy_as d w f B A,Holder.integral_swap] at hB
  rw [Holder.mix_as hl]
  have hk : tri d = tri l+(tri d-tri l) := (Nat.add_sub_of_le (tri_mono hl)).symm
  have hk' : 0 < tri d := (show 1≤tri 1 by decide).trans (tri_mono hd)
  apply Holder.combine (s:=tri l) (t:=tri d-tri l) (u:=tri d) (v:=0) (a:=0) (b:=tri d)
    hk hk' (by ring) (by ring) hw (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (Holder.mass_nonnegative hμ A) (Holder.mass_nonnegative hμ B) he hL hL hL
  · rw [←pow_add,←hk]
  · simpa only [pow_zero,mul_one] using hA
  · simpa only [pow_zero,mul_one] using hB

theorem interpolate {d l : ℕ} (hl : 1 ≤ l) (hld : l < d) {Ω : Type} [Fintype Ω]
    {w : Ω → ℝ} {f : ℕ → Ω → ℂ} {A B : Finset ℕ} {μ : ℕ → ℝ} {L M N E : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hμ : ∀ i, 0 ≤ μ i) (he : 0 ≤ E)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hN : 0 ≤ N) (hLM : L * M^(d-l) ≤ N^(d-l+1))
    (ha : mix d (d-l) w f B A ≤ L * E * mass μ B ^ tri (d-l) * mass μ A ^ (tri d - tri (d-l)))
    (hb : mix d (l-1) w f A B ≤ M * E * mass μ A ^ tri (l-1) * mass μ B ^ (tri d - tri (l-1))) :
    mix d l w f A B ≤ N * E * mass μ A ^ tri l * mass μ B ^ (tri d - tri l) := by
  rw [Holder.mix_as (Nat.sub_le _ _),Holder.integral_swap] at ha
  rw [Holder.mix_as (show l-1≤d by omega)] at hb
  rw [Holder.mix_as hld.le]
  obtain ⟨hs,ht⟩ := Holder.balance hl hld
  apply Holder.combine (Nat.add_comm (d-l) 1) (Nat.succ_pos _) hs ht hw
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (Holder.mass_nonnegative hμ A) (Holder.mass_nonnegative hμ B) he hL hM hN
  · simpa only [pow_one] using hLM
  · rw [mul_right_comm] at ha
    exact ha
  · exact hb

end OddPowers.VMVT
end
