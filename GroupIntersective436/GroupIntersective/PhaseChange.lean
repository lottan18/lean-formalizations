import GroupIntersective.MinorStage

/-! Final phase change β = −θ + ξ/X in Lemma 8.3. -/
noncomputable section
open Real Filter Polynomial GroupIntersective.Sieve
namespace GroupIntersective

theorem Subpower.add {f g : ℝ → ℝ} (hf : Subpower f) (hg : Subpower g) :
    Subpower (fun X => f X + g X) := by
  intro η hη
  have ht := (tendsto_rpow_atTop (show 0 < η/2 by positivity)).eventually_ge_atTop 2
  filter_upwards [eventually_gt_atTop 0,ht,hf (η/2) (by positivity),hg (η/2) (by positivity)]
    with X hX hb hu hv
  refine ⟨add_nonneg hu.1 hv.1,(add_le_add hu.2 hv.2).trans ?_⟩
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq
    (by rw [← Real.rpow_add hX,add_halves])

theorem endpoint_ratio {k : ℕ} {b X Y N H δ : ℝ}
    (hb : 0 < b) (hY : 0 < Y) (hH : 0 < H) (hδ : 0 < δ)
    (hx : X ≤ b*(2*Y)^k) (hn : δ/H*Y ≤ N) :
    X*δ^k ≤ (b*(2*H)^k)*N^k := calc
  _ ≤ b*(2*Y)^k*δ^k := mul_le_mul_of_nonneg_right hx (by positivity)
  _ = b*(2*(δ*Y))^k := by rw [mul_assoc,← mul_pow]; ring
  _ ≤ b*(2*(H*N))^k := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hH,mul_comm N] at hn
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hb.le
  _ = _ := by rw [← mul_assoc,mul_pow,← mul_assoc]

theorem phase_change {k K q : ℕ} {a : ℤ} {η X θ N δ ξ A Q D : ℝ} (hk : 2 ≤ k)
    (hη : 0 < η) (hX : 1 < X) (hN : 0 < N) (hNX : N ≤ X) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hQ : 0 < Q) (hA : 0 < A) (hD : 0 < D)
    (hr : X*δ^k ≤ A*N^k) (hξ : |ξ| ≤ D/δ)
    (hsmall : Q*(A+D+1) ≤ X^(η/2))
    (hq : (q:ℝ) ≤ Q/δ^K)
    (hclose : |q*(-θ+ξ/X)-a| ≤ Q/δ^K * (N^(η/2)/N^k)) :
    (q:ℝ) ≤ X^η / δ^K ∧ |q*θ-(-a:ℤ)| ≤ X^η / (X*δ^(K+k)) := by
  have hx : 0 < X := by linarith
  have hu : 1 ≤ X^(η/2) := one_le_rpow hX.le (by positivity)
  constructor
  · refine hq.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact (le_mul_of_one_le_right hQ.le (by linarith : 1 ≤ A+D+1)).trans
      (hsmall.trans (Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)))
  have hf : |q*(-θ+ξ/X)-a| * (X*δ^(K+k)) ≤ Q*A*X^(η/2) := calc
    _ ≤ (Q/δ^K * (N^(η/2)/N^k)) * (X*δ^(K+k)) :=
      mul_le_mul_of_nonneg_right hclose (by positivity)
    _ = Q*N^(η/2)*(X*δ^k / N^k) := by rw [pow_add]; field_simp
    _ ≤ Q*X^(η/2)*A := mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN.le hNX (by positivity)) hQ.le)
      ((div_le_iff₀ (by positivity)).mpr hr) (by positivity) (by positivity)
    _ = _ := by ring
  have hg : |q*ξ/X| *(X*δ^(K+k)) ≤ Q*D*X^(η/2) := calc
    _ = (q:ℝ)*|ξ|/X*(X*δ^(K+k)) := by rw [abs_div,abs_mul,abs_of_pos hx,abs_of_nonneg (by positivity : (0:ℝ) ≤ q)]
    _ ≤ (Q/δ^K)*(D/δ)/X*(X*δ^(K+k)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul hq hξ (abs_nonneg _) (by positivity)) hx.le) (by positivity)
    _ = Q*D*(δ^k/δ) := by rw [pow_add]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (((div_le_one hδ).mpr (by simpa using pow_le_pow_of_le_one hδ.le hδ1 (show 1 ≤ k by omega))).trans hu) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = |q*ξ/X-(q*(-θ+ξ/X)-a)| * (X*δ^(K+k)) := by push_cast; ring_nf
    _ ≤ (|q*ξ/X|+|q*(-θ+ξ/X)-a|) * (X*δ^(K+k)) :=
      mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
    _ ≤ Q*D*X^(η/2) + Q*A*X^(η/2) := by rw [add_mul]; exact add_le_add hg hf
    _ ≤ Q*(A+D+1)*X^(η/2) := by rw [← add_mul]; gcongr; linarith
    _ ≤ X^(η/2)*X^(η/2) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by rw [← Real.rpow_add hx,add_halves]

end GroupIntersective
