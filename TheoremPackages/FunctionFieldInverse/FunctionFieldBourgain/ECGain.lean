import FunctionFieldBourgain.ECStep

/-! Arithmetic of the contraction for the normalized mean values. The
loss in rounding the prime degree upwards is at most q^(r*k), independent
of n. Singular tuples gain two degrees of the prime. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Filter
variable {q a b δ B D E : ℝ} {r s k W n m : ℕ}

lemma saved (hk : 0 < k) (hn : n ≤ k*m) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ha : a ≤ W - δ) (hb : b ≤ a + δ/k) :
    b*n ≤ a*n + 2*m ∧ b*n ≤ a*n + (W-a)*m := by
  have hn' : (n:ℝ) ≤ k*(m:ℝ) := by exact_mod_cast hn
  have h : b*n ≤ a*n + δ*m := by
    rw [← sub_le_iff_le_add']
    have ht := mul_le_mul_of_nonneg_right (show b-a ≤ δ/k by linarith)
      (Nat.cast_nonneg (α:=ℝ) n)
    rw [sub_mul] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ δ/k)).trans_eq ?_)
    field_simp
  constructor <;> apply h.trans <;> gcongr <;> linarith

lemma bad_gain (hq : 1 < q) (hr : 0 < r) (hm : m ≤ n)
    (hB : 0 < B) (ha : b*n ≤ a*n + 2*m) :
    (D * q^((n-m)*r + m*(r-1)))^2 * (B*q^((2*(s:ℝ)-a)*n)) ≤
    (D^2 * B) * q^((2*((r+s:ℕ):ℝ)-b)*n) := by
  have hq' := zero_lt_one.trans hq
  rw [mul_pow,mul_mul_mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_add hq']
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  push_cast [Nat.cast_sub hm,Nat.cast_sub hr]
  linarith

lemma good_gain (hq : 1 < q) (hm : m ≤ n) (hn : k*m ≤ n+k) (hW : W ≤ r*k)
    (hB : 0 < B) (hE : 0 ≤ E) (ha : b*n ≤ a*n + (W-a)*m) :
    (q^m)^(2*s) * (q^(r*n) * (E * (q^m)^(r*k-W) * (B*q^((2*(s:ℝ)-a)*(n-m:ℕ))))) ≤
    (E * B * q^(r*k)) * q^((2*((r+s:ℕ):ℝ)-b)*n) := by
  have hq' := zero_lt_one.trans hq
  have hn' : (k:ℝ)*m ≤ (n:ℝ)+k := by exact_mod_cast hn
  calc
    _ = E*B * ((q^(m*(2*s)) * q^(r*n)) *
        (q^(m*(r*k-W)) * q^((2*(s:ℝ)-a)*(n-m:ℕ)))) := by rw [pow_mul,pow_mul q m]; ring
    _ ≤ E*B * (q^(r*k) * q^((2*((r+s:ℕ):ℝ)-b)*n)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_natCast q (m*(2*s)),← Real.rpow_natCast q (r*n),
        ← Real.rpow_natCast q (m*(r*k-W)),← Real.rpow_natCast q (r*k),
        ← Real.rpow_add hq',← Real.rpow_add hq',← Real.rpow_add hq',← Real.rpow_add hq']
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      push_cast [Nat.cast_sub hm,Nat.cast_sub hW]
      linarith [mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α:=ℝ) r)]
    _ = _ := by ring

lemma gain (hq : 1 < q) (hr : 0 < r) (hk : 0 < k) (hm : m ≤ n)
    (hn : n ≤ k*m) (hn' : k*m ≤ n+k) (hW : W ≤ r*k) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ha : a ≤ W - δ) (hb : b ≤ a + δ/k) (hB : 0 < B) (hE : 0 ≤ E)
    {H Y Z : ℝ} (hH : 0 ≤ H) (hH' : H ≤ D * q^((n-m)*r + m*(r-1)))
    (hY : 0 ≤ Y) (hY' : Y ≤ B*q^((2*(s:ℝ)-a)*n))
    (hZ : Z ≤ B*q^((2*(s:ℝ)-a)*(n-m:ℕ))) :
    2 * (H^2 * Y + (q^m)^(2*s) * (q^(r*n) * (E * (q^m)^(r*k-W) * Z))) ≤
      (2 * (D^2*B + E*B*q^(r*k))) * q^((2*((r+s:ℕ):ℝ)-b)*n) := by
  have hq' := zero_lt_one.trans hq
  obtain ⟨h₁,h₂⟩ := saved hk hn hδ hδ' ha hb
  rw [mul_assoc 2,add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · exact (mul_le_mul (pow_le_pow_left₀ hH hH' 2) hY' hY (by positivity)).trans
      (bad_gain hq hr hm hB h₁)
  · refine le_trans ?_ (good_gain hq hm hn' hW hB hE h₂)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hZ (by positivity)) (by positivity)) (by positivity)

end FunctionFieldBourgain.EC
