import Mathlib.Analysis.Real.Pi.Bounds
import OddPowers.Weyl
import OddPowers.Approximation

/-! The Dirichlet cutoff differs from §3 by a constant depending on k.
We also move the boundary between the two estimates by a factor M^δ,
which is absorbed by the arbitrary ε. -/

noncomputable section
open Real
namespace OddPowers

variable {k : ℕ} {σ δ M q β : ℝ}

def cutoff (k : ℕ) : ℝ := 100 * ((k:ℝ)*3^(k-1))

lemma cutoff_ge (hk : 0 < k) : 1 ≤ cutoff k := by
  have h0 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  unfold cutoff
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le h0 (one_le_pow₀ (by norm_num)))

lemma parameter_norm (ρ β : ℝ) (hρ : 0 < ρ) :
    ‖parameter ρ β‖ ≤ ρ + 2 * π * |β| := by
  unfold parameter
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,abs_of_pos Real.pi_pos,
    Complex.norm_I,mul_one,Complex.norm_ofNat,le_refl]

lemma major_scale (hk : 0 < k) (hM : 1 ≤ M) (hq : 0 < q) (hd : 0 < δ)
    (hsmall : q*cutoff k ≤ M^(1-δ))
    (hb : |β| ≤ 1/(cutoff k * M^(k-1) * q)) :
    q ≤ M ∧ ‖parameter (M^(δ-k)) β‖ * step k q (3*M) ≤ 1/8 := by
  have hD := cutoff_ge hk
  have hD0 := zero_lt_one.trans_le hD
  have hM0 := zero_lt_one.trans_le hM
  constructor
  · refine (le_mul_of_one_le_right hq.le hD).trans (hsmall.trans ?_)
    exact (rpow_le_rpow_of_exponent_le hM (by linarith : 1-δ ≤ 1)).trans_eq (rpow_one M)
  have he : M^(δ-k) * M^(k-1) = M^(δ-1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hk,Nat.cast_one,← rpow_add hM0]
    ring_nf
  have hu : M^(δ-k)*(cutoff k * M^(k-1) * q) ≤ 1 := calc
    _ = q * cutoff k * (M^(δ-k) * M^(k-1)) := by ring
    _ ≤ M^(1-δ) * (M^(δ-k) * M^(k-1)) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = 1 := by rw [he,← rpow_add hM0,show 1-δ+(δ-1)=0 by ring,rpow_zero]
  have hv := (le_div_iff₀ (by positivity)).mp hb
  have hπ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*π)
  have hs : cutoff k * M^(k-1) * q = 100 * step k q (3*M) := by
    unfold cutoff step
    rw [mul_pow]
    ring
  rw [hs] at hπ hu
  apply le_trans (mul_le_mul_of_nonneg_right (parameter_norm _ _ (by positivity))
    (by unfold step; positivity))
  linarith [Real.pi_lt_four]

lemma minor_scale (hk : 0 < k) (hs : 0 < σ) (hs' : σ ≤ 1)
    (hM : 1 ≤ M) (hq : 0 < q) (hd : 0 < δ)
    (hlarge : M^(1-δ) ≤ q*cutoff k) (hsmall : q ≤ cutoff k * M^(k-1)) :
    weylSize k σ δ M q ≤ (2*cutoff k+1)^σ * M^(1-σ+2*δ) := by
  have hM0 := zero_lt_one.trans_le hM
  have hD0 := zero_lt_one.trans_le (cutoff_ge hk)
  have h₁ : q⁻¹ ≤ cutoff k * M^(δ-1) := by
    rw [show δ-1 = -(1-δ) by ring,Real.rpow_neg hM0.le,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ hq (by positivity),one_mul,mul_comm (cutoff k)]
    exact hlarge
  have h₂ : M⁻¹ ≤ M^(δ-1) := by
    rw [← Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hM (by linarith)
  have h₃ : q/M^k ≤ cutoff k * M^(δ-1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h₂ hD0.le)
    rw [div_le_iff₀ (by positivity)]
    apply hsmall.trans_eq
    have he : M^k = M^(k-1)*M := by rw [← pow_succ,Nat.sub_add_cancel hk]
    rw [he]
    field_simp
  have h₄ : q⁻¹+M⁻¹+q/M^k ≤ (2*cutoff k+1)*M^(δ-1) := by linarith
  calc
    _ ≤ M^(1+δ)*((2*cutoff k+1)*M^(δ-1))^σ := by unfold weylSize; gcongr
    _ = (2*cutoff k+1)^σ * M^(1+δ+(δ-1)*σ) := by
      rw [mul_rpow (by positivity) (by positivity),← rpow_mul hM0.le,rpow_add hM0 (1+δ)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hM (by nlinarith)) (by positivity)

end OddPowers
