import FunctionFieldSarkozy.PrimeEstimates
import Mathlib.Analysis.SpecificLimits.Normed

/-! Section 10. Estimates on the total degree and number of primes. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical Topology
noncomputable section

theorem power_error {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 2*n*q^(n/2+1) ≤ δ*q^(n+1) := by
  have hs : 1 < √q := by nlinarith [Real.sq_sqrt (show 0 ≤ q by linarith), Real.sqrt_nonneg q]
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hs
  filter_upwards [ht.eventually_lt_const (half_pos hδ)] with n hn
  rw [pow_one,div_lt_div_iff₀ (by positivity) (by norm_num)] at hn
  have hx : (√q)^n * q^(n/2+1) ≤ q^(n+1) := by
    calc
      _ = (√q)^n * ((√q)^2)^(n/2+1) := by rw [Real.sq_sqrt (by linarith)]
      _ ≤ (√q)^(2*(n+1)) := by
        rw [← pow_mul,← pow_add]
        exact pow_le_pow_right₀ hs.le (by omega)
      _ = _ := by rw [pow_mul,Real.sq_sqrt (by linarith)]
  calc
    _ ≤ δ * (√q)^n * q^(n/2+1) := by rw [mul_comm 2]; gcongr
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx hδ.le

theorem growth (K : Type*) [Field K] [Fintype K] {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    let q := (Fintype.card K : ℝ)
    ∀ᶠ n : ℕ in atTop, 3*n < degreeMass K n ∧
      (q-1)*(degreeMass K n + (J K n : ℝ)) ≤ (1+δ)*q^(n+1) ∧
      (1-δ)*q^(n+1) ≤ (q-1)*((n:ℝ)*J K n) := by
  let q := (Fintype.card K : ℝ)
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0 < q := by linarith
  have hq' : 1 ≤ Fintype.card K := Fintype.card_pos
  filter_upwards [power_error hq (half_pos hδ),eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4/δ)] with n he hn hlarge
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have hh : q ≤ q^(n/2+1) := le_self_pow₀ hq.le (by omega)
  have hlo : q^(n+1) ≤ (q-1)*degreeMass K n + q + n*q^(n/2+1) := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr (mass_lower K n)
    push_cast [Nat.cast_sub hq'] at h
    exact h
  have hup (t : ℕ) : (q-1)*degreeMass K t ≤ q^(t+1) := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr (mass_upper K t)
    push_cast [Nat.cast_sub hq'] at h
    exact h
  have he' : q ≤ n*q^(n/2+1) :=
    hh.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hmid : (1-δ)*q^(n+1) ≤ (q-1)*degreeMass K n := by linarith
  refine ⟨?_,?_,hmid.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (mass_card K n).2) (by linarith))⟩
  · have hl : (q-1)*(3*(n:ℝ)) < (q-1)*degreeMass K n := by
      have h1 := mul_le_mul_of_nonneg_left hh hnp.le
      have h2 := mul_lt_mul_of_pos_right hδ' (pow_pos hp (n+1))
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_left hl (by linarith : 0 ≤ q-1))
  · have hc : (n:ℝ)*J K n ≤ 2*degreeMass K n + (n:ℝ)*degreeMass K (n/2) := by
      exact_mod_cast count_upper K n
    have hm := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hq.le)
    have h₁ := mul_le_mul_of_nonneg_left (hup (n/2)) hnp.le
    have h₂ := (div_le_iff₀ hδ).mp hlarge
    have h₃ := mul_le_mul_of_nonneg_right h₂ (pow_pos hp (n+1)).le
    have h₄ := mul_le_mul_of_nonneg_right
      (show δ ≤ n*δ by nlinarith) (pow_pos hp (n+1)).le
    have h₅ := mul_le_mul_of_nonneg_left (hup n) hnp.le
    apply le_of_mul_le_mul_left _ hnp
    change (n:ℝ)*((q-1)*(degreeMass K n + (J K n:ℝ))) ≤ n*((1+δ)*q^(n+1))
    linarith [hup n]

end
end FunctionFieldSarkozy.Paper
