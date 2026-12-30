import LottTheorems.Simplex.ScaleParameters

/-! # Comparing the density multiplier in (9.7) to the weight in Lemma 8.6
The variable u stands for N/ℓ and t=q(1+N²‖θ‖∞). -/
namespace LottTheorems.Simplex
open Filter Topology
noncomputable section

def densityMultiplier (K c u : ℝ) : ℝ := u^((K-1)*c/2) * Real.sqrt (u^c-1+c)

/-- Below H, replace u by the bound 2H^(L+3)/c furnished by the choice of ℓ. -/
theorem densityMultiplier_le_low {K c u v : ℝ} (hK : 1 ≤ K) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (huv : u ≤ v) : densityMultiplier K c u ≤ densityMultiplier K c v := by
  have hpow : 0 ≤ (K-1)*c/2 := div_nonneg (mul_nonneg (sub_nonneg.mpr hK) hc) (by norm_num)
  exact mul_le_mul (Real.rpow_le_rpow hu huv hpow)
    (Real.sqrt_le_sqrt (by linarith only [Real.rpow_le_rpow hu huv hc]))
    (Real.sqrt_nonneg _) (Real.rpow_nonneg (hu.trans huv) _)

/-- Above H, drop the negative constant inside the square root and use u≤(2/c)tᵐ.
The hypothesis Kmc≤γ is the imposed smallness of c in Section 9. -/
theorem densityMultiplier_le_high {K c u t m γ : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (hu : 0 < u) (ht : 1 ≤ t) (hcap : u ≤ (2/c)*t^m) (hγ : K*m*c ≤ γ) :
    densityMultiplier K c u ≤ (2/c)^(K*c/2)*t^(γ/2) := by
  have ht' : 0 ≤ t := le_trans (by norm_num) ht
  have hp : 0 ≤ K*c/2 := by positivity
  have hs : Real.sqrt (u^c) = u^(c/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]; congr 1; ring
  have h₁ : Real.sqrt (u^c-1+c) ≤ u^(c/2) := by
    rw [← hs]
    exact Real.sqrt_le_sqrt (by linarith)
  calc
    densityMultiplier K c u ≤ u^((K-1)*c/2)*u^(c/2) :=
      mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hu.le _)
    _ = u^(K*c/2) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    _ ≤ ((2/c)*t^m)^(K*c/2) := Real.rpow_le_rpow hu.le hcap hp
    _ = (2/c)^(K*c/2)*t^(m*(K*c/2)) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht' _), ← Real.rpow_mul ht']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by nlinarith only [hγ]))
      (Real.rpow_nonneg (by positivity) _)

/-- On a fixed low-t range, the actual density multiplier goes to zero. -/
theorem densityMultiplier_fixed_tendsto_zero {A : ℝ} (hA : 0 < A) (K : ℝ) :
    Tendsto (fun c : ℝ ↦ densityMultiplier K c (A/c)) (𝓝[>] 0) (𝓝 0) := by
  have he : ∀ c : ℝ, (K-1)*c/2 = ((K-1)/2)*c := fun _ ↦ by ring
  simpa only [densityMultiplier, he] using fixed_cutoff_multiplier_tendsto_zero hA ((K-1)/2)

/-- Make a uniform family small by choosing H large, then c small, as in (9.7)–(9.8).
The input may take i to index all admissible scales, vertex positions, and sets. -/
theorem uniform_major_loss_of_cutoffs {ι : Type*} (F : ℝ → ι → ℝ) (C : ℝ) {γ : ℝ}
    (hγ : 0 < γ)
    (hcut : ∀ H : ℝ, 1 ≤ H → ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i, F c i ≤ g c + C*H^(-(γ/2))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i, F c i < ε := by
  intro ε hε
  have hp : 0 < γ/2 := by linarith
  have ht : Tendsto (fun H : ℝ ↦ C*H^(-(γ/2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hp).const_mul C
  obtain ⟨H,hH,hsmall⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_order.mp ht).2 (ε/2) (by linarith))).exists
  obtain ⟨g,hg,hF⟩ := hcut H hH
  filter_upwards [hF,(tendsto_order.mp hg).2 (ε/2) (by linarith)] with c hc hgc
  intro i
  linarith only [hc i, hgc, hsmall]

end
end LottTheorems.Simplex
