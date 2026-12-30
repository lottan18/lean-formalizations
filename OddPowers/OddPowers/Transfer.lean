import OddPowers.LowerBound
import OddPowers.Near

/-! The orthogonality argument (3.4)–(3.9), with the smoothing
scale M^(k-δ) and cutoff M. The loss of 3sδ is absorbed into ε. -/
noncomputable section
open Real Filter Finset
namespace OddPowers

variable {k s M N : ℕ} {σ δ C : ℝ} {A : Finset ℕ}

def power (k s : ℕ) (σ δ : ℝ) : ℝ := (k:ℝ)-s*σ+3*s*δ

lemma power_identity (hM : 1 ≤ M) (k s : ℕ) (σ δ : ℝ) :
    ((M:ℝ)^(1-σ+2*δ))^s * (M:ℝ)^k =
      (M:ℝ)^power k s σ δ * ((M:ℝ)^(1-δ))^s := by
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast hM
  rw [← rpow_mul_natCast hM0.le,← rpow_mul_natCast hM0.le,← rpow_natCast (M:ℝ) k,
    ← rpow_add hM0,← rpow_add hM0,power]
  ring_nf

lemma transfer (hk : 1 ≤ k) (hs : 1 ≤ s) (hM : 1 ≤ M) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hC : 0 < C) (hN : N ≤ M^k) (hA : A ⊆ Icc 1 N) (ha : Avoids k s A)
    (h : ∀ α : ℝ, -(C * ((M:ℝ)^(1-σ+2*δ))^s) ≤
      (weighted k M ((M:ℝ)^(δ-k)) α ^ s).re) :
    (A.card:ℝ) ≤ 2*C*width s/height s * (M:ℝ)^power k s σ δ := by
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hM0 := zero_lt_one.trans_le hM1
  have h₁ := width_ge hs
  have h₂ := height_pos s
  have hw := zero_lt_one.trans_le h₁
  let t := (width s * (M:ℝ)^k)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have htu : t ≤ 1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hM1))
  have htv : N*π*2*t ≤ 1 := by
    unfold t
    rw [← div_eq_mul_inv,div_le_one (by positivity),width]
    calc
      _ ≤ ((s:ℝ)*(M:ℝ)^k)*π*2 := by
        have h₃ : (N:ℝ) ≤ (M:ℝ)^k := by exact_mod_cast hN
        have h₄ := h₃.trans (le_mul_of_one_le_left (by positivity)
          (show 1 ≤ (s:ℝ) by exact_mod_cast hs))
        gcongr
      _ = _ := by ring
  have hnear (α : ℝ) (hα : α ∈ Set.Icc 0 t) : width s * (M:ℝ)^k * α ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left hα.2 (by positivity : 0 ≤ width s * (M:ℝ)^k)).trans
    exact (mul_inv_cancel₀ (by positivity : width s * (M:ℝ)^k ≠ 0)).le
  have hb := compare_integral hA ha (weight_summable k s M ((M:ℝ)^(δ-k)))
    (weight_support _ _ _ _) (E:=C * ((M:ℝ)^(1-σ+2*δ))^s)
    (L:=height s * ((M:ℝ)^(1-δ))^s) (by positivity) (by positivity) ht htu htv
    (fun α => by rw [weight_power]; exact h α)
    (fun α hα => weight_near hk hM hd hd' hα.1 (hnear α hα))
  unfold t at hb
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hb
  apply le_of_mul_le_mul_right _ (by positivity : 0 < height s * ((M:ℝ)^(1-δ))^s)
  apply hb.trans_eq
  calc
    _ = 2*C*width s * (((M:ℝ)^(1-σ+2*δ))^s * (M:ℝ)^k) := by ring
    _ = _ := by rw [power_identity hM]; field_simp

lemma power_nonneg (_hk : 1 ≤ k) (hs : s ≤ k) (hσ : σ ≤ 1) (hd : 0 ≤ δ) :
    0 ≤ power k s σ δ := by
  have hsk : (s:ℝ) ≤ k := by exact_mod_cast hs
  have h₁ := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) s) hσ
  unfold power
  linarith [show 0 ≤ 3*(s:ℝ)*δ by positivity]

lemma power_exponent (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hd : 3*(s:ℝ)*δ ≤ ε) :
    (k:ℝ)⁻¹ * power k s σ δ ≤ 1-save k (s*σ)+ε := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk1
  have hu : (k:ℝ)⁻¹ * (3*s*δ) ≤ ε :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans
      (mul_le_of_le_one_left hε.le (inv_le_one_of_one_le₀ hk1))
  have hv := mul_le_mul_of_nonneg_left (min_le_left ((s:ℝ)*σ) (1/2))
    (inv_nonneg.mpr hk0.le)
  rw [power,save,mul_add,mul_sub,inv_mul_cancel₀ hk0.ne']
  linarith

end OddPowers
