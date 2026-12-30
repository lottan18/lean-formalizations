import OddPowers.Transfer

/-! # Theorem 1.1 of arXiv:2609.16595v1

The estimate is given both for an arbitrary admissible exponent, as
in the paper, and with a proved choice of exponent for every k.
In the latter form there is no input from exponential sum theory. -/
noncomputable section
open Finset Real Filter
namespace OddPowers

variable {k s : ℕ} {σ : ℝ}

private lemma choose_cutoff (hk : 1 ≤ k) (m N : ℕ) (hN : 1 ≤ N) :
    ∃ M : ℕ, m ≤ M ∧ 1 ≤ M ∧ N ≤ M^k ∧
      (M:ℝ) ≤ ((m:ℝ)+2)*(N:ℝ)^(k:ℝ)⁻¹ := by
  let X := (N:ℝ)^(k:ℝ)⁻¹
  let M := m+⌈X⌉₊
  have hX : 1 ≤ X := one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hM : X ≤ (M:ℝ) := by
    unfold M
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))
  have hM1 : (1:ℝ) ≤ M := hX.trans hM
  refine ⟨M,Nat.le_add_right _ _,by exact_mod_cast hM1,?_,?_⟩
  · have hh := pow_le_pow_left₀ (zero_le_one.trans hX) hM k
    unfold X at hh
    rw [rpow_inv_natCast_pow (by positivity) (by omega)] at hh
    exact_mod_cast hh
  change (M:ℝ) ≤ ((m:ℝ)+2)*X
  unfold M
  rw [Nat.cast_add]
  nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans hX),Nat.cast_nonneg (α:=ℝ) m]

/-- Theorem 1.1 for every admissible exponent from (2.22).
The bound σ ≤ 1/k follows from the estimate itself in WeylLimit. -/
theorem theorem_1_1 (hk : 1 < k) (ho : Odd k) (hs : 0 < s) (he : Even s)
    (hsk : s ≤ k) (hσ : Admissible k σ) : Upper k s (s*σ) := by
  have hsk' := lt_of_le_of_ne hsk (by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr ho he)
  intro ε hε
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast hs
  let δ := min 1 (ε/(3*s))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := min_le_left _ _
  have hd'' : 3*(s:ℝ)*δ ≤ ε :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  obtain ⟨C,hC,hc⟩ := weighted_lower hk ho he hsk' hσ hd
  obtain ⟨m,hm⟩ := eventually_atTop.1 (tail_eventually hk.le hd hd')
  have hσ1 : σ ≤ 1 := le_trans (le_mul_of_one_le_left hσ.1.le
    (show 1 ≤ (k:ℝ) by exact_mod_cast hk.le)) (hσ.limit hk)
  let D := 2*C*width s/height s
  have hD : 0 < D := div_pos (mul_pos (by positivity)
    (zero_lt_one.trans_le (width_ge hs))) (height_pos _)
  refine ⟨D * ((m:ℝ)+2)^power k s σ δ,by positivity,?_⟩
  intro N hN A hA ha
  obtain ⟨M,hmM,hM,hNM,hMu⟩ := choose_cutoff hk.le m N hN
  apply (transfer hk.le hs hM hd hd' hC hNM hA ha (hc M hM (hm M hmM))).trans
  have hp := power_nonneg hk.le hsk hσ1 hd.le
  apply (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hMu hp) hD.le).trans
  rw [Real.mul_rpow (by positivity) (by positivity),← rpow_mul (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (power_exponent hk.le hε hd''))
    (by positivity)

lemma odd_degree (hk : 1 < k) (ho : Odd k) : 3 ≤ k := by
  have := Nat.odd_iff.mp ho
  omega

/-- Unconditional classical Weyl specialization of Theorem 1.1. -/
theorem theorem_1_1_classical (hk : 1 < k) (ho : Odd k) (hs : 0 < s) (he : Even s)
    (hsk : s ≤ k) : Upper k s (s*((2:ℝ)^(1-(k:ℝ)))) :=
  theorem_1_1 hk ho hs he hsk (classical_admissible (odd_degree hk ho))

/-- The displayed cubic exponent 5/6. -/
theorem cubic (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ A ⊆ Icc 1 N, Avoids 3 2 A →
      (A.card:ℝ) ≤ C * (N:ℝ)^((5:ℝ)/6+ε) := by
  have h := theorem_1_1_classical (k:=3) (s:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) ε hε
  have he : (2:ℝ)^(1-((3:ℕ):ℝ)) = 1/4 := by
    rw [show 1-((3:ℕ):ℝ) = -((2:ℕ):ℝ) by norm_num,rpow_neg (by norm_num),rpow_natCast]
    norm_num
  rw [he] at h
  norm_num [save] at h ⊢
  exact h

/-- The displayed quintic exponents 1 − s/80 for s = 2, 4. -/
theorem quintic (hs : s = 2 ∨ s = 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ A ⊆ Icc 1 N, Avoids 5 s A →
      (A.card:ℝ) ≤ C * (N:ℝ)^(1-(s:ℝ)/80+ε) := by
  have h := theorem_1_1_classical (k:=5) (s:=s) (by decide) (by decide) (by omega)
    (by rw [Nat.even_iff]; omega) (by omega) ε hε
  have he : (2:ℝ)^(1-((5:ℕ):ℝ)) = 1/16 := by
    rw [show 1-((5:ℕ):ℝ) = -((4:ℕ):ℝ) by norm_num,rpow_neg (by norm_num),rpow_natCast]
    norm_num
  rw [he] at h
  rcases hs with rfl | rfl <;> norm_num [save] at h ⊢ <;> exact h

end OddPowers
