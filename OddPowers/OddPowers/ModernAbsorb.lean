import OddPowers.ModernMoment

/-! Absorb the three logarithms and the loss in the critical mean
value into the arbitrary exponent δ in (2.22). -/

noncomputable section
open Finset Real CircleMethod
namespace OddPowers.Modern
open VMVT
variable {P q d k s : ℕ} {a : ℤ} {α : ℝ}

theorem log_bound {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    (1 + log x)^3 ≤ (1+ε⁻¹)^3 * x^(ε*3) := by
  have hx₀ := zero_le_one.trans hx
  have ht := Real.log_le_rpow_div hx₀ hε
  have h : 1 + log x ≤ (1+ε⁻¹) * x^ε := by
    rw [add_mul,one_mul,mul_comm ε⁻¹,← div_eq_mul_inv]
    exact add_le_add (one_le_rpow hx hε.le) ht
  apply (pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hx)) h 3).trans_eq
  rw [mul_pow,show ε*3 = ε*((3:ℕ):ℝ) by norm_num,rpow_mul hx₀,rpow_natCast]

theorem absorb {x δ ε C J D W : ℝ} (hx : 1 ≤ x) (hε : 0 < ε)
    (he : 4*ε = (2*s:ℝ)*δ) (hc : 0 < C) (hD : 0 < D)
    (hw : 0 ≤ W) (hj : J ≤ C * (2*x)^((s:ℝ)+ε)) :
    D * J * (2*x)^s * (1+log x)^3 * W ≤
    (D * C * 2^((s:ℝ)+ε) * 2^s * (1+ε⁻¹)^3) * x^(((2*s:ℕ):ℝ)*(1+δ)) * W := by
  have hx' := zero_lt_one.trans_le hx
  have hl := log_nonneg hx
  calc
    _ ≤ D * (C * (2*x)^((s:ℝ)+ε)) * (2*x)^s * ((1+ε⁻¹)^3 * x^(ε*3)) * W := by
      have := log_bound hx hε
      gcongr
    _ = _ := by
      have hexp : ((2*s:ℕ):ℝ)*(1+δ) = (((s:ℝ)+ε)+s) + ε*3 := by
        push_cast
        linarith
      rw [hexp,Real.rpow_add hx',Real.rpow_add hx',Real.rpow_natCast,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx'.le,mul_pow]
      ring

theorem raised (hs : 1 ≤ s) (hd : 1 ≤ d) (he : 2*s=d*(d+1))
    (hm : MeanValue d s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (P q : ℕ) (a : ℤ) (α : ℝ),
      1 ≤ P → 1 ≤ q → q ≤ P^(d+1) → IsCoprime a (q:ℤ) →
      |α-a/q| ≤ 1/(q:ℝ)^2 →
      ‖∑ n ∈ Icc 1 P, term (d+1) α n‖^(2*s) ≤
        B * (P:ℝ)^(((2*s:ℕ):ℝ)*(1+δ)) * factor (d+1) P q := by
  let ε := (s:ℝ)*δ/2
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC,hj⟩ := hm ε hε
  refine ⟨max 1 (constant d s * C * 2^((s:ℝ)+ε) * 2^s * (1+ε⁻¹)^3),
    le_max_left _ _,?_⟩
  intro P q a α hP hq hQ ha hα
  have ht := hj (2*P) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at ht
  have hw := factor_pos (d+1) hP q
  refine ((moment_bound hs hd he hP hq hQ ha hα).trans
    (absorb (δ:=δ) (s:=s) (Nat.one_le_cast.mpr hP) hε (by unfold ε; ring) hC
    (constant_pos hs d) hw.le ht)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (show 0 ≤ (P:ℝ)^(((2*s:ℕ):ℝ)*(1+δ)) by positivity)) hw.le

end OddPowers.Modern
end
