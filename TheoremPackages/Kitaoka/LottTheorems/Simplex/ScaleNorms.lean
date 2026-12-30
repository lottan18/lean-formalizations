import LottTheorems.Simplex.ScaleCube
import LottTheorems.Simplex.ScaleLoss

/-! # The product of the three kinds of smoothed norms before (9.6) -/

namespace LottTheorems.Simplex
open Finset
noncomputable section

private theorem tsum_density_sq_le {d q ℓ : ℕ} (hℓ : 0 < ℓ) (A P : Finset (Point d))
    (hAP : ∀ a ∈ A, ∀ u ∈ box d ℓ, a+cubeShift q u ∈ P)
    {M : ℝ} (hM : ∀ x ∈ P, localDensity (box d ℓ) (cubeShift q) A x ≤ M) :
    ∑' x, localDensity (box d ℓ) (cubeShift q) A x ^ 2 ≤ M*A.card := by
  have hs : (box d ℓ).Nonempty := card_pos.mp (by rw [card_box]; positivity)
  rw [tsum_eq_sum (s:=P) (fun x hx ↦ by rw [localDensity_eq_zero_off _ _ _ hAP hx, zero_pow (by decide : 2 ≠ 0)])]
  exact localDensity_sq_sum_le hs (cubeShift q) A P hAP hM

/-- Bounds for the three smoothed whole-lattice second moments of §9. The balanced
variance is measured with an explicit constant depending only on d. -/
theorem smoothed_input_moments {K d q ℓ N : ℕ} {Δ : Fin K → Point d}
    {A : Finset (Point d)} (hsub : A ⊆ box d N) (hA : ¬HasSimilarCopy Δ A)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hqℓ : q*ℓ ≤ N) {M c α : ℝ} (hc : 0 ≤ c)
    (hM : M ≤ α*(N:ℝ)^c) (hcard : (A.card:ℝ) = α*(N:ℝ)^d)
    (hr : ((q*ℓ:ℕ):ℝ)/N ≤ c)
    (hind : ∀ B : Finset (Point d), B ⊆ box d ℓ → ¬HasSimilarCopy Δ B →
      (B.card:ℝ) ≤ M*(ℓ:ℝ)^((d:ℝ)-c)) :
    let f := localDensity (box d ℓ) (cubeShift q) A
    let b := localDensity (box d ℓ) (cubeShift q) (box d N)
    let u := (N:ℝ)/ℓ
    (∑' x, (f x)^2) ≤ α^2*(N:ℝ)^d*u^c ∧
    (∑' x, (b x)^2) ≤ (N:ℝ)^d ∧
    (∑' x, (f x-α*b x)^2) ≤ α^2*(N:ℝ)^d*((2+4*(2^d-1))*(u^c-1+c)) := by
  let P := box d (N+q*ℓ)
  have hm : ∀ a ∈ box d N, ∀ u ∈ box d ℓ, a+cubeShift q u ∈ P :=
    fun _ ha _ hu ↦ cubeShift_mem_enlarged ha hu
  have hs : (box d ℓ).Nonempty := card_pos.mp (by rw [card_box]; positivity)
  have hαbound := tsum_density_sq_le hℓ A P (fun a ha ↦ hm a (hsub ha))
    (fun x _ ↦ smaller_scale_density_cap hA hq hℓ hM hind x)
  have hb := tsum_density_sq_le hℓ (box d N) P hm (fun x _ ↦ localDensity_le_one hs (cubeShift q) (box d N) x)
  have hvar := smaller_scale_variance_relative hsub hA hq hℓ hqℓ hM hcard hind
  have hℓN : ℓ ≤ N := (Nat.le_mul_of_pos_left ℓ hq).trans hqℓ
  have hu : 1 ≤ (N:ℝ)/ℓ := (one_le_div (by exact_mod_cast hℓ)).2 (by exact_mod_cast hℓN)
  have hpow := Real.one_le_rpow hu hc
  have hconst : 0 ≤ (2:ℝ)^d-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  dsimp only
  refine ⟨hαbound.trans_eq (by rw [hcard]; ring), by simpa [card_box] using hb, hvar.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_nonneg hconst (sub_nonneg.mpr hpow), hc,
    mul_le_mul_of_nonneg_left hr hconst]

/-- Taking square roots and multiplying the j, 1, K−1−j factors gives precisely
the multiplier (N/ℓ)^((K−1)c/2) sqrt((N/ℓ)^c−1+c) in (9.6). -/
theorem smoothed_norm_product {K j : ℕ} (hj : j < K) {A B G S D u c : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hu : 1 ≤ u) (hc : 0 ≤ c)
    (ha : A ≤ S*u^(c/2)) (hb : B ≤ S) (hg : G ≤ D*S*Real.sqrt (u^c-1+c)) :
    A^j*G*B^(K-1-j) ≤ D*S^K*densityMultiplier K c u := by
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have hpower : (u^(c/2))^j ≤ u^(((K:ℝ)-1)*c/2) := by
    rw [← Real.rpow_mul_natCast hu'.le]
    apply Real.rpow_le_rpow_of_exponent_le hu
    have hj' : (j:ℝ) + 1 ≤ K := by exact_mod_cast hj
    nlinarith only [mul_nonneg hc (by linarith : 0 ≤ (K:ℝ)-1-j)]
  calc
    _ ≤ (S*u^(c/2))^j*(D*S*Real.sqrt (u^c-1+c))*S^(K-1-j) :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ hA ha _) hg hG (by positivity))
        (pow_le_pow_left₀ hB hb _) (pow_nonneg hB _) (by positivity)
    _ = D*(S^j*S*S^(K-1-j))*(u^(c/2))^j*Real.sqrt (u^c-1+c) := by rw [mul_pow]; ring
    _ = D*S^K*(u^(c/2))^j*Real.sqrt (u^c-1+c) := by
      rw [← pow_succ, ← pow_add, show j+1+(K-1-j)=K by omega]
    _ ≤ _ := by unfold densityMultiplier; rw [← mul_assoc]; gcongr

end
end LottTheorems.Simplex
