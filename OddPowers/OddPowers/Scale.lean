import OddPowers.ArcInput

/-! # Quantitative form of the major and minor arc calculations (3.3), (3.9) -/
noncomputable section
open Real
namespace OddPowers
variable {N q β C u δ τ : ℝ}

theorem major_power (hN : 1 ≤ N) (hq : 0 < q) (hC : 0 ≤ C) (hu₀ : 0 ≤ u) (hu : u ≤ 1)
    (hd : 0 ≤ δ) (hsmall : q ≤ N^u)
    (hb : |β| ≤ 1/(N^(1-u)*q)) :
    C * N^(1-u) * q^(1/2+δ) * (1+N*|β|)^((1:ℝ)/2) ≤
      C * (2:ℝ)^((1:ℝ)/2) * N^(1-u*min τ (1/2)+δ) := by
  have hn := zero_lt_one.trans_le hN
  have hqN := hsmall.trans ((rpow_le_rpow_of_exponent_le hN hu).trans_eq (rpow_one _))
  have hxy : N^u * N^(1-u) = N := by
    rw [← rpow_add hn,show u+(1-u)=1 by ring,rpow_one]
  have hh : q*(1+N*|β|) ≤ 2*N^u := by
    apply le_trans (b:=q*(1+N*(1/(N^(1-u)*q)))) (by gcongr)
    have he : q*(N*(1/(N^(1-u)*q))) = N^u := by
      field_simp
      linarith
    linarith
  calc
    _ = C * N^(1-u) * q^δ * (q*(1+N*|β|))^((1:ℝ)/2) := by
      rw [rpow_add hq,mul_rpow hq.le (by positivity)]
      ring
    _ ≤ C * N^(1-u) * N^δ * (2*N^u)^((1:ℝ)/2) := by gcongr
    _ = C * (2:ℝ)^((1:ℝ)/2) * N^(1-u*(1/2)+δ) := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),← rpow_mul hn.le,
        show 1-u*(1/2)+δ = (1-u)+δ+u*(1/2) by ring,rpow_add hn,rpow_add hn]
      ring
    _ ≤ _ := by
      gcongr
      exact min_le_right _ _

theorem minor_power (hN : 1 ≤ N) (hq : 0 < q) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (ht : 0 ≤ τ) (hlarge : N^u ≤ q) (hsmall : q ≤ N^(1-u)) :
    C * N^(1+δ) * (1/q + 1/N^u + q/N)^τ ≤
      C * 3^τ * N^(1-u*min τ (1/2)+δ) := by
  have hn := zero_lt_one.trans_le hN
  have hh : 1/q + 1/N^u + q/N ≤ 3*(1/N^u) := by
    have h₁ := one_div_le_one_div_of_le (by positivity) hlarge
    have h₂ : q/N ≤ 1/N^u := by
      rw [div_le_div_iff₀ hn (by positivity),one_mul]
      refine (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans_eq ?_
      rw [← rpow_add hn,sub_add_cancel,rpow_one]
    linarith
  calc
    _ ≤ C * N^(1+δ) * (3*(1/N^u))^τ := by gcongr
    _ = C * 3^τ * N^(1-u*τ+δ) := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity),one_div,
        ← rpow_neg hn.le,← rpow_mul hn.le,show 1-u*τ+δ = (1+δ)+(-u)*τ by ring,
        rpow_add hn (1+δ)]
      ring
    _ ≤ _ := by
      gcongr
      exact min_le_left _ _

end OddPowers
