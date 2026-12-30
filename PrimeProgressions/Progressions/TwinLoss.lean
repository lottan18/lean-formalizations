import Progressions.TwinPrimeSum
import Progressions.TwinMass
import Progressions.Residues
import Mathlib.NumberTheory.Primorial

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Progressions.Twins

variable {k N w b n : ℕ} {h : Fin k → ℕ} {f : ℕ → ℝ} {ε δ C β : ℝ}

theorem discarded_prime (hε : 0 ≤ ε)
    (hb : b ∈ allowed (univ.image h) (primorial w))
    (hn : n ∈ discarded (univ.image h) ε N) (hr : n % primorial w = b) :
    ∃ i : Fin k, ∃ p ∈ (Ioc w ⌊(2*(N:ℝ))^ε⌋₊).filter Nat.Prime, p ∣ n + h i := by
  obtain ⟨hn,hl⟩ := mem_filter.mp hn
  unfold roughAt Rough at hl
  push Not at hl
  obtain ⟨p,hp,hd,hpn⟩ := hl
  obtain ⟨v,hv,hv'⟩ := (hp.prime.dvd_finsetProd_iff (fun t => n+t)).mp hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  have hw : w < p := by
    by_contra! hw'
    have hpw := hp.dvd_primorial_iff.mpr hw'
    have hh : n ≡ b [MOD primorial w] := by
      rw [Nat.ModEq,hr,Nat.mod_eq_of_lt (allowed_mem.mp hb).1]
    exact (allowed_mem.mp hb).2 p hp hpw _ (mem_image_of_mem h (mem_univ i))
      (((hh.add_right (h i)).dvd_iff hpw).mp hv')
  have hn' : (n:ℝ) ≤ 2*N := by exact_mod_cast (mem_Icc.mp hn).2
  exact ⟨i,p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hw,(Nat.le_floor_iff' hp.ne_zero).mpr
    (hpn.trans (rpow_le_rpow (by positivity) hn' hε))⟩,hp⟩,hv'⟩

theorem discarded_union (hε : 0 ≤ ε)
    (hb : b ∈ allowed (univ.image h) (primorial w))
    (hf : ∀ n ∈ Ioc N (2*N), 0 ≤ f n) :
    ∑ n ∈ discarded (univ.image h) ε N with n % primorial w = b, f n ≤
      ∑ i : Fin k, ∑ p ∈ (Ioc w ⌊(2*(N:ℝ))^ε⌋₊).filter Nat.Prime,
        ∑ n ∈ Ioc N (2*N) with n % primorial w = b ∧ p ∣ n + h i, f n := by
  let D := (discarded (univ.image h) ε N).filter fun n => n % primorial w = b
  let P := (Ioc w ⌊(2*(N:ℝ))^ε⌋₊).filter Nat.Prime
  let g := fun (n : ℕ) (i : Fin k) (p : ℕ) =>
    if n % primorial w = b ∧ p ∣ n + h i then f n else 0
  have hD : D ⊆ Ioc N (2*N) := by
    intro n hn
    obtain ⟨ha,hb'⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
    exact mem_Ioc.mpr ⟨ha,hb'⟩
  have hg (n : ℕ) (hn : n ∈ Ioc N (2*N)) (i : Fin k) (p : ℕ) : 0 ≤ g n i p :=
    ite_nonneg (hf n hn) le_rfl
  calc
    _ ≤ ∑ n ∈ D, ∑ i, ∑ p ∈ P, g n i p := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn',hr⟩ := mem_filter.mp hn
      obtain ⟨i,p,hp,hd⟩ := discarded_prime hε hb hn' hr
      have hs := hg n (hD hn)
      apply le_trans _ (single_le_sum (f := fun j => ∑ p ∈ P, g n j p)
        (fun j _ => sum_nonneg fun p _ => hs j p) (mem_univ i))
      apply le_trans _ (single_le_sum (f := g n i) (fun p _ => hs i p) hp)
      exact (if_pos ⟨hr,hd⟩).symm.le
    _ ≤ ∑ n ∈ Ioc N (2*N), ∑ i, ∑ p ∈ P, g n i p :=
      sum_le_sum_of_subset_of_nonneg hD fun n hn _ =>
        sum_nonneg fun i _ => sum_nonneg fun p _ => hg n hn i p
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      exact (sum_filter _ _).symm


theorem residue_loss_bound (hε : 0 ≤ ε)
    (hb : b ∈ allowed (univ.image h) (primorial w))
    (hf : ∀ n ∈ Ioc N (2*N), 0 ≤ f n) {Y : ℝ}
    (hp : ∀ i : Fin k, ∀ p : ℕ, p.Prime → w < p → (p:ℝ) ≤ (2*(N:ℝ))^ε →
      (∑ n ∈ Ioc N (2*N) with n % primorial w = b ∧ p ∣ n + h i, f n) ≤
        C * Y * (log p / log N + 1/(p:ℝ))^2 / p + (N:ℝ)^β) :
    (∑ n ∈ discarded (univ.image h) ε N with n % primorial w = b, f n) ≤
      (k:ℝ) * (C * Y * (∑ p ∈ (Ioc w ⌊(2*(N:ℝ))^ε⌋₊).filter Nat.Prime,
        (log p / log N + 1/(p:ℝ))^2 / p) + (2*(N:ℝ))^ε * (N:ℝ)^β) := by
  let P := (Ioc w ⌊(2*(N:ℝ))^ε⌋₊).filter Nat.Prime
  have hc : (P.card:ℝ) ≤ (2*(N:ℝ))^ε := by
    apply le_trans _ (Nat.floor_le (by positivity : 0 ≤ (2*(N:ℝ))^ε))
    rw [Nat.cast_le]
    apply (card_filter_le _ _).trans
    rw [Nat.card_Ioc]
    exact Nat.sub_le _ _
  apply (discarded_union hε hb hf).trans
  apply le_trans (b := ∑ _i : Fin k, ∑ p ∈ P,
    (C * Y * ((log p / log N + 1/(p:ℝ))^2 / p) + (N:ℝ)^β))
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro p hp'
    obtain ⟨hp',hpr⟩ := mem_filter.mp hp'
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hp'
    rw [← mul_div_assoc]
    exact hp i p hpr h₁ ((Nat.le_floor_iff' hpr.ne_zero).mp h₂)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hc (by positivity))) (Nat.cast_nonneg _)

private theorem prime_error {Y : ℕ → ℝ} (hY : ∀ᶠ N : ℕ in atTop, (N:ℝ)^((1+β)/2) ≤ Y N)
    (he : ε < (1-β)/2) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (2*(N:ℝ))^ε * (N:ℝ)^β ≤ δ * Y N := by
  let r := (1+β)/2 - (ε+β)
  have hr : 0 < r := by unfold r; linarith
  have ht := (tendsto_rpow_atTop hr).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop ((2:ℝ)^ε/δ)),
    hY,eventually_gt_atTop 0] with N hn hy hpos
  change (2:ℝ)^ε/δ ≤ (N:ℝ)^r at hn
  have hn' := (div_le_iff₀ hδ).mp hn
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr hpos
  rw [Real.mul_rpow (by norm_num) hN.le,mul_assoc,← Real.rpow_add hN]
  apply (mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ (N:ℝ)^(ε+β))).trans
  rw [mul_comm _ δ,mul_assoc,← Real.rpow_add hN,show r + (ε+β) = (1+β)/2 by unfold r; ring]
  exact mul_le_mul_of_nonneg_left hy hδ.le


theorem exists_residue_loss_below (h : Fin k → ℕ) {w : ℕ → ℕ} {Y : ℕ → ℝ}
    (hw : Tendsto w atTop atTop) (hC : 0 < C) (hδ : 0 < δ) (hβ : β < 1)
    (hY : ∀ᶠ N : ℕ in atTop, (N:ℝ)^((1+β)/2) ≤ Y N) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < η ∧ ∀ᶠ N : ℕ in atTop,
      ∀ b ∈ allowed (univ.image h) (primorial (w N)), ∀ f : ℕ → ℝ,
      (∀ n ∈ Ioc N (2*N), 0 ≤ f n) →
      (∀ i : Fin k, ∀ p : ℕ, p.Prime → w N < p → (p:ℝ) ≤ (2*(N:ℝ))^ε →
        (∑ n ∈ Ioc N (2*N) with n % primorial (w N) = b ∧ p ∣ n + h i, f n) ≤
          C * Y N * (log p / log N + 1/(p:ℝ))^2 / p + (N:ℝ)^β) →
      (∑ n ∈ discarded (univ.image h) ε N with n % primorial (w N) = b, f n) ≤
        δ * Y N := by
  let D := δ / (2*((k:ℝ)+1))
  have hD : 0 < D := by unfold D; positivity
  have hbudget : (k:ℝ)*(D+D) ≤ δ := by
    calc
      _ ≤ ((k:ℝ)+1)*(D+D) := by gcongr; linarith
      _ = δ := by unfold D; field_simp; ring
  obtain ⟨ε,he,he',hs⟩ := exists_prime_sum hw (div_pos hD hC)
    (lt_min hη (by linarith : (0:ℝ)<(1-β)/2))
  obtain ⟨heη,heβ⟩ := lt_min_iff.mp he'
  refine ⟨ε,he,heη,?_⟩
  filter_upwards [hs,prime_error hY heβ hD,hY] with N hs ht hy
  intro b hb f hf hp
  have hy' : 0 ≤ Y N := (by positivity : 0 ≤ (N:ℝ)^((1+β)/2)).trans hy
  apply (residue_loss_bound he.le hb hf hp).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hs (mul_nonneg hC.le hy')) ht) (Nat.cast_nonneg k)).trans
  rw [show C * Y N * (D/C) = D * Y N by field_simp,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hbudget hy'

theorem exists_residue_loss (h : Fin k → ℕ) {w : ℕ → ℕ} {Y : ℕ → ℝ}
    (hw : Tendsto w atTop atTop) (hC : 0 < C) (hδ : 0 < δ) (hβ : β < 1)
    (hY : ∀ᶠ N : ℕ in atTop, (N:ℝ)^((1+β)/2) ≤ Y N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      ∀ b ∈ allowed (univ.image h) (primorial (w N)), ∀ f : ℕ → ℝ,
      (∀ n ∈ Ioc N (2*N), 0 ≤ f n) →
      (∀ i : Fin k, ∀ p : ℕ, p.Prime → w N < p → (p:ℝ) ≤ (2*(N:ℝ))^ε →
        (∑ n ∈ Ioc N (2*N) with n % primorial (w N) = b ∧ p ∣ n + h i, f n) ≤
          C * Y N * (log p / log N + 1/(p:ℝ))^2 / p + (N:ℝ)^β) →
      (∑ n ∈ discarded (univ.image h) ε N with n % primorial (w N) = b, f n) ≤
        δ * Y N := by
  obtain ⟨ε,he,_,hs⟩ := exists_residue_loss_below h hw hC hδ hβ hY zero_lt_one
  exact ⟨ε,he,hs⟩

end Progressions.Twins
