import Maynard.Small

/-! Quantitative rough translates, as used in (1.1).
This part concerns the external result cited in Theorem B. -/
open Filter Finset Real PrimeGaps
open scoped Classical ContDiff
noncomputable section
namespace Progressions.Twins

variable {k m N b : ℕ} {a c ε : ℝ}
  {F : EuclideanSpace ℝ (Fin k) → ℝ} {h : Fin k → ℕ}

lemma hit_count (hi : Function.Injective h) (n : ℕ) :
    primeHits (univ.image h) n = (univ.filter fun i => (n + h i).Prime).card := by
  unfold primeHits
  rw [filter_image,card_image_of_injective _ hi]

lemma surplus_eq (hi : Function.Injective h) (hb : b < sieveModulus N)
    (m : ℕ) (a : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) :
    (∑ n ∈ Ioc N (2*N) with n % sieveModulus N = b,
      surplus (univ.image h) m (weights h a F N) n) =
    S₂ h (coeffs N a F) N (b : ZMod (sieveModulus N)) -
      m * S₁ h (coeffs N a F) N (b : ZMod (sieveModulus N)) := by
  unfold surplus S₂ S₁ weights
  simp_rw [cast_class hb,hit_count hi,sub_mul]
  rw [sum_sub_distrib,mul_sum]

theorem cap_on_rough (h : Fin k → ℕ)
    (ha' : a < 1/2) (he : 0 < ε)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : Function.support F ⊆ 𝓡 k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ n ∈ Ioc N (2*N),
      roughAt (univ.image h) ε n →
        weights h a F N n ≤ C * (L k (sieveModulus N) N)^2 := by
  have hc := HasCompactSupport.of_support_subset_isCompact
    EuclideanSpace.isCompact_scaledStdSimplex hs
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hF.continuous
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨C,hC,hcap⟩ := tupleWeight_cap_eventually (univ.image h) he h
    (fun i => mem_image_of_mem _ (mem_univ i)) (show 0 < B+1 by linarith)
  refine ⟨C,hC,?_⟩
  filter_upwards [hcap,eventually_ge_atTop 2] with N hcap hN
  intro n hn hr
  have hpos := (Nat.zero_le N).trans_lt (mem_Ioc.mp hn).1
  have hrN : ⌊(N:ℝ)^a⌋₊ ≤ N :=
    Nat.floor_le_of_le ((rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
      (show a ≤ 1 by linarith)).trans_eq (rpow_one _))
  have hdy : n ∈ dyadic N := mem_Icc.mpr (mem_Ioc.mp hn)
  unfold weights
  rw [Slice.weight_support h (coeffs N a F) hpos]
  apply hcap n hdy hr hasPermissibleSupport_y₀ hrN
  intro r
  rw [y₀_apply]
  split
  · rw [← Real.norm_eq_abs]
    exact (hB _).trans (by linarith)
  · rw [abs_zero]; linarith


/-- Given a positive margin in the smooth Maynard inequality, pass from
the weighted estimate to a quantitative count with all shifts rough. -/
theorem count_of_margin (hk : 2 ≤ k) (hadm : GPYSieveS1.IsAdmissible h)
    (ha : 0 < a) (ha' : a < 1/2) (hc : 0 < c)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : Function.support F ⊆ 𝓡 k)
    (hm : ∀ᶠ N : ℕ in atTop, ∀ v : ZMod (sieveModulus N),
      (∀ i, ((v.val : ℤ) + h i).gcd (sieveModulus N) = 1) →
      c * massScale k (sieveModulus N) N ≤ S₂ h (coeffs N a F) N v -
        m * S₁ h (coeffs N a F) N v) :
    ∃ ε : ℝ, 0 < ε ∧ Count (univ.image h) m ε := by
  have hh := hadm.1.injective
  have had : Admissible (univ.image h) := by
    intro p hp
    obtain ⟨q,hq⟩ := hadm.2 p hp
    exact ⟨q,fun j hj he => hq j hj he.symm⟩
  obtain ⟨ε,he,hε⟩ := small_loss hk hadm ha ha' hF hs
    (show 0 < c/(2*((k:ℝ)+1)) by positivity)
  obtain ⟨C,hC,hcap⟩ := cap_on_rough h ha' he hF hs
  refine ⟨ε,he,count_of_normalized h hh had sieveLevel (weights h a F) hc hC ?_⟩
  filter_upwards [hm,hε,hcap] with N hm hl ht
  refine ⟨fun n _ => weights_nonneg _ _ _ _ _,ht,fun b hb => ⟨?_,hl b hb⟩⟩
  rw [surplus_eq hh (allowed_mem.mp hb).1]
  exact hm _ (class_gcd hb)

theorem sorted_admissible {H : Finset ℕ} (ha : Admissible H) (hc : H.card = k) :
    GPYSieveS1.IsAdmissible (H.orderEmbOfFin hc) := by
  refine ⟨(H.orderEmbOfFin hc).strictMono,?_⟩
  rw [H.image_orderEmbOfFin_univ hc]
  intro p hp
  obtain ⟨q,hq⟩ := ha p hp
  exact ⟨q,fun j hj he => hq j hj (Nat.ModEq.symm he)⟩

end Progressions.Twins
