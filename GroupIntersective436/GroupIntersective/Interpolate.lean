import GroupIntersective.Sampling

/-! Geometric interpolation in (12.9). The selection cost is charged
once per large prime. All exponential sums in a band use a common ξ. -/
noncomputable section
open Real Finset
namespace GroupIntersective.Sparse

def sigma (ε : ℝ) := 1/(2+ε/6)
def rho (ε : ℝ) := 1/(2+ε/2)
def saving (ε : ℝ) := rho ε * (2+ε) - 1
def slope (ε : ℝ) := sigma ε - rho ε
def rate (ε L : ℝ) := 8192 * L^(-saving ε)
def tailRatio (ε : ℝ) := exp (-slope ε)
def stepRatio (ε L : ℝ) := rate ε L * (1-tailRatio ε)⁻¹

variable {ε M E L H : ℝ} {d : ℕ}

theorem saving_pos (he : 0 < ε) : 0 < saving ε := by
  unfold saving rho
  rw [sub_pos,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  linarith

theorem slope_pos (he : 0 < ε) : 0 < slope ε :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))

theorem tailRatio_lt (he : 0 < ε) : tailRatio ε < 1 := by
  rw [tailRatio,exp_lt_one_iff]
  exact neg_lt_zero.mpr (slope_pos he)

theorem log_interpolate {a f g : ℝ} (he : 0 < ε) (hd : 1 ≤ d)
    (hf : a ≤ f + d*(g + log L - log d))
    (hg : a ≤ f + d*(g + log d - (1+ε)*log L) + H) :
    a ≤ f + d*(g - saving ε*log L) + rho ε*H := by
  have hr : 0 < rho ε := by unfold rho; positivity
  have hr' : rho ε ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hx := mul_nonneg (show 0 ≤ 1-2*rho ε by linarith)
    (mul_nonneg (Nat.cast_nonneg d) (log_nonneg hd'))
  unfold saving
  linarith only [hx,mul_le_mul_of_nonneg_left hf (by linarith : 0 ≤ 1 - rho ε),
    mul_le_mul_of_nonneg_left hg hr.le]

theorem interpolate (he : 0 < ε) (hL : 1 ≤ L) (hd : 1 ≤ d) (hM : 0 < M)
    (h₁ : E ≤ M * (8192 * L / d)^d)
    (h₂ : E ≤ (80*exp 1*d/L^(1+ε))^d * exp H * M) :
    E ≤ M * (rate ε L)^d * exp (rho ε*H) := by
  have hL0 : 0 < L := by linarith
  have hd' : 0 < (d:ℝ) := by positivity
  rcases le_or_gt E 0 with h|h
  · exact h.trans (by unfold rate; positivity)
  have hf := log_le_log h h₁
  have hg := log_le_log h h₂
  rw [log_mul hM.ne' (by positivity),log_pow,log_div (by positivity) hd'.ne',
    log_mul (by norm_num) hL0.ne'] at hf
  rw [log_mul (by positivity) hM.ne',log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_pow,log_div (by positivity) (by positivity),
    log_mul (by positivity) hd'.ne',log_rpow hL0] at hg
  have hk : log (80*exp 1) ≤ log 8192 :=
    log_le_log (by positivity) (by linarith [exp_one_lt_d9])
  apply (log_le_log_iff h (by unfold rate; positivity)).mp
  rw [log_mul (by unfold rate; positivity) (exp_pos _).ne',log_exp,
    log_mul hM.ne' (by unfold rate; positivity),log_pow,rate,log_mul (by norm_num)
    (by positivity),log_rpow hL0,neg_mul,← sub_eq_add_neg]
  exact log_interpolate he hd hf (by linarith only [hg,mul_le_mul_of_nonneg_left hk hd'.le])

variable {D B ξ : ℝ} {t : ℕ} {P : Finset (ℕ × ℕ)} {v : Fin d → ℕ}
  {A : Finset ℤ}

theorem weighted_bands (he : 0 < ε) (hB : exp 1 ≤ B)
    (hs : ∀ z ∈ P, InClass D B t d z) (hv : ∀ z ∈ P, bands B d z.1 = v) :
    weighted ε A ξ P ≤ qDecay 2 (ε/6) t * exp (-(sigma ε) * height v) * energy A ξ P := by
  rw [weighted,energy,mul_sum]
  apply sum_le_sum
  intro z hz
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  obtain ⟨hq,_⟩ := mem_fractions.mp (hs z hz).1
  have hq' : 0 < z.1 := by omega
  have hh := band_product hB (large_card (hs z hz)) hq'
  rw [hv z hz,(hs z hz).2.1] at hh
  have ht : 0 < t := (hs z hz).2.1 ▸ Nat.pos_of_ne_zero (star_full _).1
  have hs' : 0 < sigma ε := by unfold sigma; positivity
  simp only [qDecay,Nat.cast_ofNat,neg_div]
  change (z.1:ℝ)^(-sigma ε) ≤ (t:ℝ)^(-sigma ε) * _
  apply (Real.rpow_le_rpow_of_nonpos (by positivity) hh (neg_nonpos.mpr hs'.le)).trans
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.exp_mul, mul_comm (height v)]

theorem equation_12_9 (he : 0 < ε) (hL : 1 ≤ L) (hB : exp 1 ≤ L^(1+ε))
    (hd : 1 ≤ d) (hM : 0 < M)
    (hs : ∀ z ∈ P, InClass D (L^(1+ε)) t d z)
    (hv : ∀ z ∈ P, bands (L^(1+ε)) d z.1 = v)
    (h₁ : energy A ξ P ≤ M * (8192 * L / d)^d)
    (h₂ : energy A ξ P ≤ (80*exp 1*d/L^(1+ε))^d * exp (height v) * M) :
    weighted ε A ξ P ≤ qDecay 2 (ε/6) t * M * (rate ε L)^d *
      ∏ i : Fin d, (tailRatio ε)^(v i) := by
  apply (weighted_bands he hB hs hv).trans
  apply (mul_le_mul_of_nonneg_left (interpolate he hL hd hM h₁ h₂)
    (by unfold qDecay; positivity : 0 ≤ qDecay 2 (ε/6) t * exp (-(sigma ε)*height v))).trans_eq
  have ht : (∏ i : Fin d, (tailRatio ε)^(v i)) =
      exp (-(sigma ε)*height v) * exp (rho ε*height v) := by
    rw [← exp_add,show -(sigma ε)*height v + rho ε*height v = -slope ε * height v by
      unfold slope; ring,height,mul_sum,exp_sum]
    apply prod_congr rfl
    intro i _
    rw [tailRatio,mul_comm,Real.exp_nat_mul]
  rw [ht]
  ring

end GroupIntersective.Sparse
