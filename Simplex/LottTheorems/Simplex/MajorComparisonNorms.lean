import LottTheorems.Simplex.MajorPoint
import LottTheorems.Simplex.ScaleNorms
import LottTheorems.Simplex.MixedNorms

/-! The constants and balanced vertex in the pointwise major-arc estimate. -/
namespace LottTheorems.Simplex
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000

private theorem major_prod_one {K : ℕ} {j : ℕ} (hj : j < K) (f : Fin K → ℝ)
    (hf : ∀ i, 0 ≤ f i) {A G : ℝ}
    (hA : 0 ≤ A) (ho : ∀ i, i.val ≠ j → f i ≤ A) (hg : f ⟨j,hj⟩ ≤ G) :
    (∏ i, f i) ≤ A^(K-1)*G := by
  let v : Fin K := ⟨j,hj⟩
  rw [← prod_erase_mul _ _ (mem_univ v)]
  apply mul_le_mul _ hg (hf v) (by positivity)
  calc
    _ ≤ ∏ _i ∈ univ.erase v, A := prod_le_prod (fun i _ => hf i)
      (fun i hi => ho i (fun he => (mem_erase.mp hi).1 (Fin.ext he)))
    _ = _ := by rw [prod_const,card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin]

theorem major_mixed_l1 {K d N j : ℕ} {A : Finset (Point d)} (hsub : A ⊆ box d N)
    {α : ℝ} (ha : 0 ≤ α) (hcard : (A.card:ℝ) = α*(N:ℝ)^d) (hj : j < K) :
    (∏ i : Fin K, ∑ x ∈ box d N,
      |balancedInputs (fun _ => indicatorWeight A) (fun _ _ => α) j i x|) ≤
      2 * (α^K * (N:ℝ)^(K*d)) := by
  have he : (α*(N:ℝ)^d)^(K-1)*(2*α*(N:ℝ)^d) = 2 * (α^K * (N:ℝ)^(K*d)) := by
    rw [mul_assoc (2:ℝ),mul_left_comm _ (2:ℝ),← pow_succ,show K-1+1=K by omega,mul_pow,
      ← pow_mul,Nat.mul_comm d K]
  refine le_trans (major_prod_one hj _ (fun i => sum_nonneg fun x _ => abs_nonneg _)
    (by positivity) ?_ ?_) he.le
  · intro i hi
    by_cases hij : i.val < j
    · have hiw (x : Point d) : 0 ≤ indicatorWeight A x := by unfold indicatorWeight; split <;> norm_num
      simp only [balancedInputs,hij,ite_true,abs_of_nonneg (hiw _)]
      rw [sum_indicatorWeight hsub,hcard]
    · simp [balancedInputs,hij,hi,abs_of_nonneg ha,card_box,mul_comm]
  · simpa [balancedInputs] using balanced_indicator_l1 hsub ha hcard

theorem majorSmooth_indicator {d N q ℓ : ℕ} {A : Finset (Point d)} (hsub : A ⊆ box d N)
    (y : Point d) : majorSmooth N q ℓ (indicatorWeight A) y =
      localDensity (box d ℓ) (cubeShift q) A y := by
  rw [majorSmooth_box,localDensity]
  congr 1
  apply sum_congr rfl
  intro u _
  by_cases h : y - cubeShift q u ∈ A
  · simp [majorZero,h,indicatorWeight,hsub h]
  · simp [majorZero,h,indicatorWeight]

theorem majorSmooth_constant {d N q ℓ : ℕ} (α : ℝ) (y : Point d) :
    majorSmooth N q ℓ (fun _ => α) y =
      α*localDensity (box d ℓ) (cubeShift q) (box d N) y := by
  rw [majorSmooth_box,localDensity, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro u _
  simp [majorZero,mul_ite]

theorem majorSmooth_balanced {d N q ℓ : ℕ} {A : Finset (Point d)} (hsub : A ⊆ box d N)
    (α : ℝ) (y : Point d) : majorSmooth N q ℓ (fun x => indicatorWeight A x - α) y =
      localDensity (box d ℓ) (cubeShift q) A y -
        α*localDensity (box d ℓ) (cubeShift q) (box d N) y := by
  rw [← majorSmooth_indicator hsub,← majorSmooth_constant, majorSmooth_box,majorSmooth_box,
    majorSmooth_box,← sub_div,← Finset.sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro u _
  unfold majorZero
  split <;> simp

def majorVarianceFactor (d : ℕ) : ℝ := Real.sqrt (2+4*(2^d-1))

/-- Only the balanced vertex needs the variance gain. The other vertices
all satisfy the same upper bound by the induction cap. -/
theorem major_mixed_l2 {K d N q ℓ j : ℕ} {Δ : Fin K → Point d}
    {A : Finset (Point d)} (hsub : A ⊆ box d N) (hfree : ¬HasSimilarCopy Δ A)
    (hq : 0 < q) (hℓ : 0 < ℓ) (hqℓ : q*ℓ ≤ N) {M c α : ℝ} (hc : 0 ≤ c)
    (ha : 0 ≤ α) (hM : M ≤ α*(N:ℝ)^c) (hcard : (A.card:ℝ) = α*(N:ℝ)^d)
    (hr : ((q*ℓ:ℕ):ℝ)/N ≤ c)
    (hind : ∀ B : Finset (Point d), B ⊆ box d ℓ → ¬HasSimilarCopy Δ B →
      (B.card:ℝ) ≤ M*(ℓ:ℝ)^((d:ℝ)-c)) (hj : j < K) :
    (∏ i : Fin K, majorSmoothNorm N q ℓ
      (balancedInputs (fun _ => indicatorWeight A) (fun _ _ => α) j i)) ≤
      majorVarianceFactor d * (α * Real.sqrt ((N:ℝ)^d))^K *
        densityMultiplier K c ((N:ℝ)/ℓ) := by
  obtain ⟨h₁,h₂,h₃⟩ := smoothed_input_moments hsub hfree hq hℓ hqℓ hc hM hcard hr hind
  let S := α * Real.sqrt ((N:ℝ)^d)
  let u := (N:ℝ)/ℓ
  have hS : 0 ≤ S := mul_nonneg ha (Real.sqrt_nonneg _)
  have hℓN := (Nat.le_mul_of_pos_left ℓ hq).trans hqℓ
  have hu : 1 ≤ u := (one_le_div (by exact_mod_cast hℓ : (0:ℝ)<ℓ)).mpr
    (by exact_mod_cast hℓN)
  have hu' : 0 ≤ u := zero_le_one.trans hu
  have hv : 0 ≤ 2+4*((2:ℝ)^d-1) := by linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=d)]
  have he : Real.sqrt (α^2*(N:ℝ)^d) = S := by
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha]
  have hD : 0 ≤ majorVarianceFactor d := Real.sqrt_nonneg _
  refine (major_prod_one hj (fun i => majorSmoothNorm N q ℓ
      (balancedInputs (fun _ => indicatorWeight A) (fun _ _ => α) j i)) (fun _ => Real.sqrt_nonneg _) (A:=S*u^(c/2)) (by positivity)
    (G:=majorVarianceFactor d*S*Real.sqrt (u^c-1+c)) ?_ ?_).trans ?_
  · intro i hi
    by_cases hij : i.val < j
    · have hiw : balancedInputs (fun _ => indicatorWeight A) (fun _ _ => α) j i = indicatorWeight A :=
        by funext x; simp [balancedInputs,hij]
      simp only [hiw,majorSmoothNorm,majorSmooth_indicator hsub]
      refine (Real.sqrt_le_sqrt h₁).trans_eq ?_
      rw [Real.sqrt_mul (by positivity),he]
      change S*Real.sqrt (u^c) = _
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hu',div_eq_mul_one_div c]
    · have hiw : balancedInputs (fun _ => indicatorWeight A) (fun _ _ => α) j i = fun _ => α :=
        by funext x; simp [balancedInputs,hij,hi]
      simp only [hiw,majorSmoothNorm,majorSmooth_constant,mul_pow,
        tsum_mul_left]
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₂ (sq_nonneg α))).trans ?_
      rw [he]
      exact le_mul_of_one_le_right hS (Real.one_le_rpow hu (by positivity))
  · have hiw : balancedInputs (fun _ => indicatorWeight A) (fun _ _ => α) j (⟨j,hj⟩ : Fin K) =
        fun x => indicatorWeight A x - α := by funext x; simp [balancedInputs]
    simp only [hiw,majorSmoothNorm,majorSmooth_balanced hsub]
    refine (Real.sqrt_le_sqrt h₃).trans_eq ?_
    rw [Real.sqrt_mul (by positivity),he,Real.sqrt_mul hv]
    unfold majorVarianceFactor
    dsimp only [u]
    ring
  · have hh := smoothed_norm_product (K:=K) (j:=K-1) (by omega)
      (A:=S*u^(c/2)) (B:=S) (G:=majorVarianceFactor d*S*Real.sqrt (u^c-1+c))
      (by positivity) hS (by positivity) hS hD hu hc le_rfl le_rfl le_rfl
    simpa only [Nat.sub_self,pow_zero,mul_one] using hh

end
end LottTheorems.Simplex
