import LottTheorems.Simplex.ScaleLoss
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The low/high cutoff gives a small multiple of the weight in Lemma 8.6
Section 9, (9.7); the same choice of c works for every permitted q, a, θ and N. -/
namespace LottTheorems.Simplex
noncomputable section
open MeasureTheory Filter Topology Finset

/-- Uniform comparison of the *actual* loss with t^γ. For u=N/ℓ the hypothesis
u≤(2/c)tᵐ is the floor bound, with m=L+3. -/
theorem densityMultiplier_uniformly_small {K m γ : ℝ} (hK : 1 ≤ K) (hm : 0 ≤ m) (hγ : 0 < γ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ t u : ℝ,
    1 ≤ t → 0 < u → u ≤ (2/c)*t^m → densityMultiplier K c u ≤ ε*t^γ := by
  have htail : Tendsto (fun H : ℝ ↦ 2*H^(-(γ/2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < γ/2 by linarith)).const_mul (2:ℝ)
  obtain ⟨H,hH,hHt⟩ := ((eventually_ge_atTop (1:ℝ)).and ((tendsto_order.mp htail).2 ε hε)).exists
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hA : 0 < 2*H^m := by positivity
  have hlow := (tendsto_order.mp (densityMultiplier_fixed_tendsto_zero hA K)).2 ε hε
  have htwo := (tendsto_order.mp (fixed_cutoff_rpow_tendsto_one (show (0:ℝ)<2 by norm_num) (K/2))).2 2 (by norm_num)
  have hid : Tendsto (fun c : ℝ ↦ c) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hexp : Tendsto (fun c : ℝ ↦ (K*m)*c) (𝓝[>] 0) (𝓝 0) := by simpa using hid.const_mul (K*m)
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hid).2 1 zero_lt_one,
    (tendsto_order.mp hexp).2 γ hγ, hlow, htwo] with c hc hc1 hmc hl ht2
  have hcp : 0 < c := hc
  intro t u ht hu hcap
  have htp := zero_lt_one.trans_le ht
  have htγ : 1 ≤ t^γ := Real.one_le_rpow ht hγ.le
  by_cases hsmall : t ≤ H
  · have huv : u ≤ 2*H^m/c := calc
      _ ≤ (2/c)*t^m := hcap
      _ ≤ (2/c)*H^m := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow htp.le hsmall hm) (by positivity)
      _ = _ := by ring
    exact (densityMultiplier_le_low hK hcp.le hu.le huv).trans
      (hl.le.trans (le_mul_of_one_le_right hε.le htγ))
  · have hfact : (2/c)^(K*c/2) ≤ 2 := by simpa only [show K*c/2 = (K/2)*c by ring] using ht2.le
    calc
      _ ≤ (2/c)^(K*c/2)*t^(γ/2) := densityMultiplier_le_high (by linarith) hcp hc1.le hu ht hcap hmc.le
      _ ≤ 2*(H^(-(γ/2))*t^γ) := mul_le_mul hfact (cutoff_tail_weight hHp (le_of_not_ge hsmall) hγ.le)
        (Real.rpow_nonneg htp.le _) (by norm_num)
      _ = (2*H^(-(γ/2)))*t^γ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hHt.le (Real.rpow_nonneg htp.le _)

/-- The summation in (9.7) is uniform over the sets of numerators, denominators,
integration boxes, and the nonnegative weights. Only the γ-moment on the right is needed. -/
theorem major_weighted_density_sum {ι X : Type*} [MeasurableSpace X] (μ : Measure X)
    {K m γ ε : ℝ} (hK : 1 ≤ K) (hm : 0 ≤ m) (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ (S : Finset ι) (A : ι → Set X) (w t u : ι → X → ℝ),
    (∀ i ∈ S, ∀ x, 0 ≤ w i x) → (∀ i ∈ S, ∀ x ∈ A i, 1 ≤ t i x) →
    (∀ i ∈ S, ∀ x ∈ A i, 0 < u i x ∧ u i x ≤ (2/c)*(t i x)^m) →
    (∀ i ∈ S, MeasurableSet (A i)) →
    (∀ i ∈ S, IntegrableOn (fun x ↦ densityMultiplier K c (u i x)*w i x) (A i) μ) →
    (∀ i ∈ S, IntegrableOn (fun x ↦ (t i x)^γ*w i x) (A i) μ) →
    (∑ i ∈ S, ∫ x in A i, densityMultiplier K c (u i x)*w i x ∂μ) ≤
      ε*(∑ i ∈ S, ∫ x in A i, (t i x)^γ*w i x ∂μ) := by
  filter_upwards [densityMultiplier_uniformly_small hK hm hγ hε] with c hc
  intro S A w t u hw ht hu hA hf hg
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← integral_const_mul]
  apply integral_mono_ae (hf i hi) ((hg i hi).const_mul _)
  filter_upwards [ae_restrict_mem (hA i hi)] with x hx
  calc
    _ ≤ (ε*(t i x)^γ)*w i x := mul_le_mul_of_nonneg_right
      (hc _ _ (ht i hi x hx) (hu i hi x hx).1 (hu i hi x hx).2) (hw i hi x)
    _ = _ := by ring

end
end LottTheorems.Simplex
