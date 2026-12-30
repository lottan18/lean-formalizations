import OddPowers.VMVTBroadSlices

/-! Splitting costs at most one power of the number of residue classes
per signal factor. -/

noncomputable section
open Finset
namespace OddPowers.VMVT.Broad

variable {Ω : Type} [Fintype Ω] {t : ℕ → ℕ} {w : Ω → ℝ} {f : ℕ → Ω → ℂ}
    {S T A B : Finset ℕ} {μ : ℕ → ℝ} {p d l H a b n i j : ℕ} {E L : ℝ}

lemma split_energy (hn : 0 < n) (hw : ∀ x, 0 ≤ w x)
    (d : ℕ) (t : ℕ → ℕ) (S : Finset ℕ) (f : ℕ → Ω → ℂ) :
    energy d w f S ≤ (n:ℝ)^power d * ∑ i ∈ range n, energy d w f (cut n t S i) := by
  unfold energy
  conv => rhs; rhs; rw [sum_comm]
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (signal_pow hn t S f x _) (hw x)

lemma split_mix (hn : 0 < n) (hw : ∀ x, 0 ≤ w x)
    (d l : ℕ) (t : ℕ → ℕ) (A B : Finset ℕ) (f : ℕ → Ω → ℂ) :
    mix d l w f A B ≤
      (n:ℝ)^(power d - power l) * ∑ i ∈ range n, mix d l w f A (cut n t B i) := by
  unfold mix
  conv => rhs; rhs; rw [sum_comm]
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp_rw [← mul_sum]
  rw [mul_left_comm ((n:ℝ)^_),mul_left_comm ((n:ℝ)^_)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (signal_pow hn t B f x _) (pow_nonneg (norm_nonneg _) _)) (hw x)

lemma trivial_linear (hp : p.Prime) (hd : 1 ≤ d) (H : ℕ) :
    Linear p d H ((p:ℝ)^(H * power d)) := by
  intro Ω _ t w f S μ E hw hμ hE _ hB
  have h : 0 < p^H := pow_pos hp.pos _
  have hh := sum_le_sum (s:=range (p^H)) (fun j _ => hB _ (sub _ _ _ _) (ball p H t S j))
  rw [← mul_sum] at hh
  have hm := hh.trans (mul_le_mul_of_nonneg_left (mass_pow h t S hμ (tri_pos hd)) hE)
  have he := (split_energy h hw d t S f).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  simpa only [Nat.cast_pow,pow_mul,mul_assoc] using he

lemma separated_bound (hp : p.Prime) (hl : l ≤ d)
    {M : ℝ} (hM : 0 ≤ M)
    (hm : Mixed p d l H b (M / (p:ℝ)^(b * (power d + 1))))
    (hw : ∀ x, 0 ≤ w x) (hμ : ∀ z, 0 ≤ μ z) (hE : 0 ≤ E)
    (hR : Rich p d H t w f S) (hB : Blocks p d H t w f S μ E)
    (hij : i ≠ j) : mix d l w f (cut p t S i) (cut p t S j) ≤ M * E * mass μ S ^ tri d := by
  let U := cut p t S i
  let V := cut p t S j
  let W := fun k => cut (p^b) t V k
  let D := (p:ℝ)^(b * (power d + 1))
  have hd : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hd' : 0 < D := by unfold D; positivity
  have hn : 0 < p^b := pow_pos hp.pos _
  have hU : U ⊆ S := sub _ _ _ _
  have hV : V ⊆ S := sub _ _ _ _
  have he (k) : mix d l w f U (W k) ≤ M / D * E * mass μ S ^ tri d := by
    have hk : W k ⊆ V := sub _ _ _ _
    have hw' := hk.trans hV
    have hs := union_subset hU hw'
    have hs' : Apart p t U (W k) := fun z hz r hr => separate t S hij z hz r (hk hr)
    refine (hm t w f U (W k) μ E hw hμ hE (hR.mono hs) (hB.mono hs)
      (ball_one p t S i) (ball p b t V k) hs').trans ?_
    rw [mul_assoc (M / D * E),← show mass μ S ^ tri l * mass μ S ^ (tri d - tri l) =
      mass μ S ^ tri d by rw [← pow_add,Nat.add_sub_of_le (tri_mono hl)]]
    have hpw := pow_le_pow_left₀ (mass_nn hμ U) (mass_le hμ hU) (tri l)
    have hqw := pow_le_pow_left₀ (mass_nn hμ _) (mass_le hμ hw') (tri d - tri l)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hpw hqw (pow_nonneg (mass_nn hμ _) _) (pow_nonneg (mass_nn hμ _) _))
      (by positivity)
  have hi := card_max (s:=range (p^b)) (g:=fun k => mix d l w f U (W k)) (fun k _ => he k)
  rw [card_range] at hi
  have hs := (split_mix hn hw d l t U V f).trans (mul_le_mul_of_nonneg_left hi (by positivity))
  have h1 : 1 ≤ ((p^b:ℕ):ℝ) := by exact_mod_cast hn
  have h2 := pow_le_pow_right₀ h1 (Nat.sub_le (power d) (power l))
  refine hs.trans ((mul_le_mul_of_nonneg_right h2 (by
    have := mass_nn hμ S
    positivity)).trans_eq ?_)
  have hd'' : (((p^b:ℕ):ℝ)^power d) * ((p^b:ℕ):ℝ) = D := by
    rw [← pow_succ,Nat.cast_pow,← pow_mul]
  rw [← mul_assoc,hd'']
  field_simp

end OddPowers.VMVT.Broad

namespace OddPowers.VMVT

theorem trivial_loss {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) : ∃ η, Loss p d η := by
  refine ⟨Real.log (p:ℝ) * power d,1,le_rfl,fun H => ?_⟩
  have hx : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [one_mul,show Real.log (p:ℝ) * (power d:ℝ) * H = ((H * power d:ℕ):ℝ) *
    Real.log p by push_cast; ring,Real.exp_nat_mul,Real.exp_log hx]
  exact @Broad.trivial_linear p d hp hd H

end OddPowers.VMVT
end
