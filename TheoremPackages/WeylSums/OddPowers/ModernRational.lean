import OddPowers.ModernRow

/-! At a rational approximant the reciprocal sum has the three
terms q⁻¹, P⁻¹ and q/P^k in (2.22). -/

noncomputable section
open Finset Real CircleMethod
namespace OddPowers.Modern
open VMVT
variable {P q d k s : ℕ} {a : ℤ} {α : ℝ}

def factor (k P q : ℕ) : ℝ := (q:ℝ)⁻¹ + (P:ℝ)⁻¹ + q/(P:ℝ)^k

def scale (k : ℕ) : ℝ := 5 + 12*(k:ℝ) + 24*k*k + 8*k

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

theorem factor_pos (k : ℕ) (hP : 1 ≤ P) (q : ℕ) : 0 < factor k P q := by
  unfold factor
  positivity

theorem row_arith {U V Q X K L J : ℝ} (hq : 0 < Q) (hu : 0 ≤ U)
    (hk : 0 ≤ K) (hl : 1 ≤ L) (hj : 0 ≤ J) (hj' : J ≤ K*L)
    (huv : U ≤ V) (hqv : Q ≤ V) (hxv : X ≤ V) (hm : U*X/Q ≤ V) :
    U + 2 * ((3 * (K*X) / Q + 1) * (2 * U + 4 * Q * J)) ≤
      (5 + 12*K + 24*K*K + 8*K) * V * L := by
  have hv := hu.trans huv
  have hl' : 0 ≤ L := by linarith
  have hvl : V ≤ V*L := le_mul_of_one_le_right hv hl
  calc
    _ = 5*U + 12*K*(U*X/Q) + 24*K*(X*J) + 8*(Q*J) := by field_simp; ring
    _ ≤ 5*(V*L) + 12*K*(V*L) + 24*K*(V*(K*L)) + 8*(V*(K*L)) := by
      have huu := huv.trans hvl
      have hmm := hm.trans hvl
      gcongr
    _ = _ := by ring

theorem row_estimate (hs : 1 ≤ s) (hd : 1 ≤ d) (hP : 1 ≤ P) (hq : 1 ≤ q)
    (hQ : q ≤ P^(d+1)) (ha : IsCoprime a (q:ℤ)) (hα : |α - a/q| ≤ 1/(q:ℝ)^2) :
    row (d+1) P (length s P d) α ≤
      scale (d+1) * (length s P d * (P:ℝ) * factor (d+1) P q) * (1+log P) := by
  let U := (length s P d:ℝ)
  let K := ((d+1:ℕ):ℝ)
  have hP₁ : 1 ≤ (P:ℝ) := Nat.one_le_cast.mpr hP
  have hq₁ : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr hq
  have hp := zero_lt_one.trans_le hP₁
  have hq' := zero_lt_one.trans_le hq₁
  have hK : 1 ≤ K := by unfold K; norm_cast; omega
  have hU : (P:ℝ)^d ≤ U := by
    unfold U length
    push_cast
    exact (pow_le_pow_left₀ hp.le (show (P:ℝ) ≤ 2 * P by linarith) _).trans
      (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hs))
  have hl := log_nonneg hP₁
  have hj : 1 + log q ≤ K * (1 + log P) := by
    have hlog := Real.log_le_log hq' (show (q:ℝ) ≤ (P:ℝ)^(d+1) by exact_mod_cast hQ)
    rw [log_pow] at hlog
    unfold K at *
    linarith
  have hU₀ : 0 ≤ U := by unfold U; positivity
  have he : U*P*factor (d+1) P q = U*P/q + U + (U/(P:ℝ)^d)*q := by
    unfold factor
    rw [pow_succ]
    field_simp
  have hm : (q:ℝ) ≤ (U/(P:ℝ)^d)*q :=
    le_mul_of_one_le_left hq'.le ((one_le_div (by positivity)).mpr hU)
  have hv : U ≤ U*P*factor (d+1) P q := by
    rw [he]
    linarith [show 0 ≤ U*P/q by positivity]
  have hx : (P:ℝ) ≤ U :=
    (by simpa using pow_le_pow_right₀ hP₁ hd : (P:ℝ) ≤ (P:ℝ)^d).trans hU
  have ht := sum_Icc_expSumCap_const_le hq (show 1 ≤ (d+1)*P by
    exact Nat.mul_pos (Nat.succ_pos _) hP) hU₀ ha hα
  rw [Nat.cast_mul] at ht
  unfold row
  apply (add_le_add_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)) U).trans
  apply row_arith hq' hU₀ (zero_le_one.trans hK) (by linarith)
    (by linarith [log_nonneg hq₁]) hj hv _ (hx.trans hv)
  · rw [he]; linarith [show 0 ≤ U*P/q by positivity]
  · rw [he]; linarith [show 0 ≤ U*P/q by positivity]

end OddPowers.Modern
end
