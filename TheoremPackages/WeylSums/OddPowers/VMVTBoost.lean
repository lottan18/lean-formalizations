import OddPowers.VMVTIteration
import OddPowers.VMVTImprove

/-! One positive improvement, uniform in the initial exponent above ε. -/
noncomputable section
open Finset
namespace OddPowers.VMVT


variable {p d n l q H b : ℕ} {η ε δ C : ℝ}

lemma choose_scale (hq : 1 ≤ q) (hh : q*q ≤ H) :
    ∃ b, 1 ≤ b ∧ q ∣ b ∧ q*b ≤ H ∧ H ≤ 2*q*b := by
  let r := H/(q*q)
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le (Nat.mul_pos hq hq)).mpr (by simpa using hh)
  refine ⟨q*r,Nat.mul_pos hq hr,dvd_mul_right _ _,?_,?_⟩
  · rw [←mul_assoc]
    exact Nat.mul_div_le _ _
  have he : H < q*q * (r+1) := by
    have hm := Nat.mod_lt H (Nat.mul_pos hq hq)
    have hs : H % (q*q) + q*q*r = H := Nat.mod_add_div _ _
    rw [mul_add,mul_one]
    omega
  exact he.le.trans (by
    rw [show 2*q*(q*r)=q*q*(2*r) by ring]
    exact Nat.mul_le_mul_left _ (by omega))

lemma Loss.up (loss : Loss p d ε) (h : ε ≤ η) : Loss p d η := by
  obtain ⟨C,hC,hc⟩ := loss
  refine ⟨C,hC,?_⟩
  intro H Ω iΩ t w f S μ E hw hμ he hr hs
  have hm : 0 ≤ mass μ S := sum_nonneg fun i _ => hμ i
  have h₀ : 0 ≤ C := by linarith
  apply (hc H t w f S μ E hw hμ he hr hs).trans
  gcongr

def fee (p d : ℕ) : ℝ := ((power d:ℝ) + 1) * Real.log p

lemma pay (hp : p.Prime) (hc : 1 ≤ C)
    (hfee : fee p d + 1 ≤ slope d n l * (η+δ))
    (hs : 2*δ*H ≤ (b:ℝ)) :
    cost d n l (η+δ) δ C H b ≤ C * Real.exp (η*H) / (p:ℝ)^(b*(power d+1)) := by
  have hpp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have he : (p:ℝ)^(b*(power d+1)) = Real.exp (fee p d * b) := by
    have hv : fee p d * b = ((b*(power d+1):ℕ):ℝ) * Real.log p := by
      unfold fee
      push_cast
      ring
    rw [hv,Real.exp_nat_mul,Real.exp_log hpp]
  rw [he,mul_div_assoc,←Real.exp_sub,cost]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right hfee (Nat.cast_nonneg (α:=ℝ) b)]

lemma small_step (hq : 1 ≤ q) (hH : H ≤ 2*q*b) :
    2*(1/(4*(q:ℝ)))*H ≤ (b:ℝ) := by
  have he : (H:ℝ) ≤ 2*q*b := by exact_mod_cast hH
  have hp : 0 < (q:ℝ) := by positivity
  field_simp
  linarith

theorem improvement (hp : p.Prime) (hd : 2 ≤ d) (hdp : d < p)
    (lower : ∀ i, 1 ≤ i → i < d → Critical p i) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η, ε ≤ η → Loss p d (η+δ) → Loss p d η := by
  have hd' : 1 ≤ d := by omega
  obtain ⟨n,l,hl,hld,hs⟩ := slope_large hd ((fee p d + 1) / ε)
  rw [div_lt_iff₀ he] at hs
  have hf : 0 ≤ fee p d := mul_nonneg (by positivity)
    (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
  have ht : 0 ≤ slope d n l := by
    by_contra! hn
    linarith [mul_neg_of_neg_of_pos hn he]
  let q := mesh d n l
  have hq : 1 ≤ q := mesh_pos hd' n l
  let δ : ℝ := 1/(4*q)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro η hη h
  obtain ⟨C,hC,hc⟩ := iterations hp hd' hdp lower h n hld hδ
  refine improve hp hd' hl hld (rescale hp hd' hdp) (he.trans_le hη) ⟨C,hC,q*q,?_⟩
  intro H hH
  obtain ⟨b,hb,hdiv,hlo,hhi⟩ := choose_scale hq hH
  refine ⟨b,hb,?_⟩
  intro Ω iΩ
  exact Mixed.up (hc H b hb hdiv hlo) (pay hp hC
    (hs.le.trans (mul_le_mul_of_nonneg_left (by linarith) ht)) (small_step hq hhi))

theorem close_iteration (hp : p.Prime) (hd : 2 ≤ d) (hdp : d < p)
    (lower : ∀ i, 1 ≤ i → i < d → Critical p i) : Critical p d := by
  intro ε he
  obtain ⟨δ,hδ,himp⟩ := improvement hp hd hdp lower he
  obtain ⟨η,h⟩ := trivial_loss hp (by omega : 1 ≤ d)
  obtain ⟨n,hn⟩ := exists_nat_gt ((η - ε)/δ)
  rw [div_lt_iff₀ hδ] at hn
  have step (k : ℕ) : Loss p d (ε+k*δ) → Loss p d ε := by
    induction k with
    | zero => simpa
    | succ k ih =>
      intro hk
      apply ih
      apply himp _ (le_add_of_nonneg_right (by positivity))
      rwa [Nat.cast_succ,add_mul,one_mul,←add_assoc] at hk
  exact step n (h.up (by linarith))

end OddPowers.VMVT
end

