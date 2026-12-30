import OddPowers.ModernAbsorb

/-! Take the 2s-th root. At the critical mean value index with
d=k−1 we have 2s=k(k−1), giving the modern Weyl exponent. -/

noncomputable section
open Finset Real CircleMethod
namespace OddPowers.Modern
open VMVT
variable {P q d k s : ℕ} {a : ℤ} {α : ℝ}

theorem from_mean (hd : 2 ≤ d) (he : 2*s=d*(d+1)) (hm : MeanValue d s) :
    Admissible (d+1) (1/(((d+1:ℕ):ℝ)*d)) := by
  have hs : 1 ≤ s := by
    by_contra! h
    have h₀ := Nat.mul_pos (show 0 < d by omega) (show 0 < d+1 by omega)
    rw [← he] at h₀
    omega
  let N := 2*s
  have hn : N ≠ 0 := by unfold N; omega
  have hθ : 1/(((d+1:ℕ):ℝ)*d) = (N:ℝ)⁻¹ := by
    rw [one_div]
    unfold N
    rw [he,Nat.cast_mul,mul_comm]
  rw [hθ]
  have hθ' : 0 < (N:ℝ)⁻¹ := by positivity
  refine ⟨hθ',fun δ hδ => ?_⟩
  obtain ⟨B,hB,h⟩ := raised hs (by omega) he hm δ hδ
  have hB' := zero_lt_one.trans_le hB
  let C := B^(N:ℝ)⁻¹
  have hc : 1 ≤ C := one_le_rpow hB hθ'.le
  refine ⟨C,zero_lt_one.trans_le hc,?_⟩
  intro P q a α hP hq ha hα
  have hP₁ : 1 ≤ (P:ℝ) := Nat.one_le_cast.mpr hP
  have hp := zero_lt_one.trans_le hP₁
  have hw := factor_pos (d+1) hP q
  change _ ≤ C * ((P:ℝ)^(1+δ) * factor (d+1) P q ^ (N:ℝ)⁻¹)
  by_cases hQ : q ≤ P^(d+1)
  · apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by unfold C; positivity) hn).mp
    rw [mul_pow,mul_pow,show C^N = B from Real.rpow_inv_natCast_pow hB'.le hn,
      Real.rpow_inv_natCast_pow hw.le hn,← Real.rpow_mul_natCast hp.le,mul_comm (1+δ)]
    simpa only [mul_assoc,N] using h P q a α hP hq hQ ha hα
  have hw₁ : 1 ≤ factor (d+1) P q := by
    unfold factor
    apply le_add_of_nonneg_of_le (by positivity)
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast (lt_of_not_ge hQ).le)
  have hp' : (P:ℝ) ≤ (P:ℝ)^(1+δ) := by
    conv_lhs => rw [← Real.rpow_one (P:ℝ)]
    exact rpow_le_rpow_of_exponent_le hP₁ (by linarith)
  have htriv : ‖∑ n ∈ Icc 1 P, term (d+1) α n‖ ≤ (P:ℝ) := by
    apply (norm_sum_le _ _).trans_eq
    simp [term,Nat.card_Icc]
  exact (htriv.trans hp').trans ((le_mul_of_one_le_right (by positivity)
    (one_le_rpow hw₁ hθ'.le)).trans (le_mul_of_one_le_left (by positivity) hc))

end OddPowers.Modern
end
