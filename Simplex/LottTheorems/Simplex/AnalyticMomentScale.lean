import LottTheorems.Simplex.BalancedCuts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The powers of scale in the full cut moment

The rectangular count in B.1 yields a saving of two powers per crossing edge
after normalizing the operator. The fractional cover then yields two powers
per edge of the whole simplex, as in (7.5).
-/

namespace LottTheorems.Simplex
open Finset

/-- Normalization of the rectangular moment at n = s+t+1. -/
theorem rectangular_moment_power {s t : ℕ} {P C B : ℝ} (hP : 0 < P)
    (hB : B ≤ C*P^((s+t+1)*(s+t)-2*s*t)) :
    (P^(s+t)*B) / P^((s+t)*(s+t+2)) ≤ C/P^(2*s*t) := by
  have hn : 2*s*t ≤ (s+t+1)*(s+t) := by nlinarith
  have hpow : P^(s+t)*P^((s+t+1)*(s+t)-2*s*t)*P^(2*s*t) = P^((s+t)*(s+t+2)) := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn, ← pow_add]
    congr 1
    ring
  apply (div_le_div_iff₀ (pow_pos hP _) (pow_pos hP _)).mpr
  calc
    _ ≤ (P^(s+t)*(C*P^((s+t+1)*(s+t)-2*s*t)))*P^(2*s*t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (pow_nonneg hP.le _)) (pow_nonneg hP.le _)
    _ = C*(P^(s+t)*P^((s+t+1)*(s+t)-2*s*t)*P^(2*s*t)) := by ring
    _ = _ := by rw [hpow]

/-- The dimensional threshold d ≥ 4K+4 gives the strict moment slack
τ > K+2 used on the minor arcs. -/
theorem balancedCutTau_gt {K d : ℕ} (hK : 2 ≤ K) (hd : 4*K+4 ≤ d) :
    (K : ℝ)+2 < balancedCutTau K d := by
  have hc : 2 * (K.choose 2) ≤ K*(K-1) := by
    rw [Nat.choose_two_right, Nat.mul_comm 2]
    exact Nat.div_mul_le_self _ 2
  let s := K/2
  have hfloor : K^2 ≤ 4*(K^2/4)+1 := by
    rw [← balanced_side_product]
    rcases (show K=2*s ∨ K=2*s+1 by dsimp [s]; omega) with he | he
    · have ht : K-K/2=s := by dsimp [s]; omega
      rw [ht]
      change K^2 ≤ 4*(s*s)+1
      calc
        K^2 = (2*s)^2 := congrArg (·^2) he
        _ ≤ _ := by nlinarith
    · have ht : K-K/2=s+1 := by dsimp [s]; omega
      rw [ht]
      change K^2 ≤ 4*(s*(s+1))+1
      calc
        K^2 = (2*s+1)^2 := congrArg (·^2) he
        _ ≤ _ := by nlinarith
  have hl : (0 : ℝ) < K.choose 2 := by exact_mod_cast Nat.choose_pos hK
  have hkre : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hdre : 4*(K:ℝ)+4 ≤ d := by exact_mod_cast hd
  have hcre : 2*(K.choose 2:ℝ) ≤ K*((K:ℝ)-1) := by
    exact_mod_cast (show 2*(K.choose 2:ℝ) ≤ K*((K:ℝ)-1) by
      simpa only [Nat.cast_mul, Nat.cast_two, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] using
        (Nat.cast_le.mpr hc : ((2*(K.choose 2):ℕ):ℝ) ≤ ((K*(K-1):ℕ):ℝ)))
  have hfre : (K:ℝ)^2 ≤ 4*((K^2/4:ℕ):ℝ)+1 := by exact_mod_cast hfloor
  unfold balancedCutTau
  apply (lt_div_iff₀ (by positivity)).mpr
  have h₁ := mul_le_mul_of_nonneg_left hcre (by linarith : 0 ≤ (K:ℝ)+2)
  have h₂ := mul_le_mul_of_nonneg_left hfre (by linarith : 0 ≤ (K:ℝ)+1)
  have h₃ := mul_le_mul_of_nonneg_right hdre (Nat.cast_nonneg (K^2/4) : 0 ≤ ((K^2/4:ℕ):ℝ))
  nlinarith

/-- The paper's explicit uniform choice of minor-arc extraction exponent. -/
theorem minor_cut_gamma_pos {K d : ℕ} (hK : 2 ≤ K) (hd : 4*K+4 ≤ d) :
    0 < min 1 (balancedCutTau K d - K - 2) ∧
    (2*(K:ℝ)+4) + 2*min 1 (balancedCutTau K d - K - 2) ≤ 2*balancedCutTau K d := by
  refine ⟨lt_min (by norm_num) (by linarith [balancedCutTau_gt hK hd]), ?_⟩
  linarith [min_le_right (1:ℝ) (balancedCutTau K d - K - 2)]

/-- Weighted crossing volume of all balanced cuts. -/
theorem balanced_crossing_weight_total {K : ℕ} (hK : 2 ≤ K) :
    (K/2 : ℕ) * ((K-K/2 : ℕ) : ℝ) * balancedCutWeight K * (balancedCuts K).card = K.choose 2 := by
  have hb : 0 < (balancedCuts K).card := by
    obtain ⟨e,he⟩ : (simplexEdges K).Nonempty := by
      apply Finset.card_pos.mp
      simpa [simplexEdges] using Nat.choose_pos (k := 2) hK
    have hx := balancedCut_exact_cover hK he
    by_contra h
    have hempty : balancedCuts K = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
    simp [hempty] at hx
  have hs : 0 < K/2 := by omega
  have ht : 0 < K-K/2 := by omega
  have hs' : ((K/2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht' : ((K-K/2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hb' : ((balancedCuts K).card : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [balancedCutWeight, ← balanced_side_product]
  push_cast
  field_simp

/-- Summing the weighted exponent over the cuts produces exactly −2L. -/
theorem balanced_moment_scale {K : ℕ} (hK : 2 ≤ K) {P : ℝ} (hP : 0 < P) :
    (∏ _C : ↥(balancedCuts K),
      (P^(-(2*(((K/2 : ℕ):ℝ)*((K-K/2 : ℕ):ℝ)))))^(balancedCutWeight K)) =
      P^(-(2*(K.choose 2 : ℝ))) := by
  simp only [← Real.rpow_mul hP.le, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    ← Real.rpow_mul_natCast hP.le]
  congr 1
  linarith only [balanced_crossing_weight_total hK]

end LottTheorems.Simplex
