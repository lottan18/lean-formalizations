import LottTheorems.Simplex.Count

/-! # The multilinear expansion in Section 9, following (9.5)
Lott–Magyar–Ponagandla, arXiv:2609.13126v4. -/
namespace LottTheorems.Simplex
noncomputable section
open Finset

/-- The j-th term has F before j, the balanced input F−H at j, and H after j. -/
def balancedInputs {K : ℕ} {X : Type*} (F H : Fin K → X → ℝ) (j : ℕ)
    (i : Fin K) (x : X) : ℝ :=
  if i.val < j then F i x else if i.val = j then F i x - H i x else H i x

private def hybridInputs {K : ℕ} {X : Type*} (F H : Fin K → X → ℝ) (j : ℕ)
    (i : Fin K) (x : X) : ℝ := if i.val < j then F i x else H i x

private theorem prod_hybrid_step {K : ℕ} {X : Type*} (F H : Fin K → X → ℝ)
    (z : Fin K → X) {j : ℕ} (hj : j < K) :
    (∏ i, hybridInputs F H (j+1) i (z i)) - (∏ i, hybridInputs F H j i (z i)) =
      ∏ i, balancedInputs F H j i (z i) := by
  classical
  let k : Fin K := ⟨j,hj⟩
  let T := univ.erase k
  let f (i : Fin K) := hybridInputs F H (j+1) i (z i)
  let g (i : Fin K) := hybridInputs F H j i (z i)
  let h (i : Fin K) := balancedInputs F H j i (z i)
  have hf : (∏ i ∈ T, f i) = ∏ i ∈ T, g i := by
    apply prod_congr rfl
    intro i hi
    have hne : i.val ≠ j := fun eq ↦ (mem_erase.mp hi).1 (Fin.ext eq)
    have hlt : i.val < j+1 ↔ i.val < j := by omega
    simp only [f, g, hybridInputs, hlt]
  have hh : (∏ i ∈ T, h i) = ∏ i ∈ T, g i := by
    apply prod_congr rfl
    intro i hi
    have hne : i.val ≠ j := fun eq ↦ (mem_erase.mp hi).1 (Fin.ext eq)
    simp only [h, g, hybridInputs, balancedInputs, if_neg hne]
  change (∏ i, f i) - (∏ i, g i) = ∏ i, h i
  rw [← prod_erase_mul univ f (mem_univ k), ← prod_erase_mul univ g (mem_univ k),
    ← prod_erase_mul univ h (mem_univ k), hf, hh, ← mul_sub]
  simp [f, g, h, k, hybridInputs, balancedInputs]

/-- The exact K-term expansion of the actual weighted configuration count. -/
theorem weightedCount_sub_eq_sum {K d : ℕ} (Δ : Fin K → Point d) (N R : ℕ)
    (F H : Fin K → Point d → ℝ) :
    weightedCount Δ N R F - weightedCount Δ N R H =
      ∑ j ∈ range K, weightedCount Δ N R (balancedInputs F H j) := by
  let W (j : ℕ) := weightedCount Δ N R (hybridInputs F H j)
  have h0 : W 0 = weightedCount Δ N R H := by
    apply congrArg (weightedCount Δ N R)
    funext i x
    simp [hybridInputs]
  have hK : W K = weightedCount Δ N R F := by
    apply congrArg (weightedCount Δ N R)
    funext i x
    simp [hybridInputs, i.isLt]
  rw [← h0, ← hK, ← sum_range_sub W K]
  apply sum_congr rfl
  intro j hj
  simp only [W, weightedCount, ← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  exact fun z _ ↦ prod_hybrid_step F H z (mem_range.mp hj)

/-- Pull one copy of α from every vertex factor. -/
theorem weightedCount_scale_all {K d : ℕ} (Δ : Fin K → Point d) (N R : ℕ)
    (H : Fin K → Point d → ℝ) (α : ℝ) :
    weightedCount Δ N R (fun i x ↦ α*H i x) = α^K * weightedCount Δ N R H := by
  simp only [weightedCount, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← mul_sum, mul_div_assoc]

/-- The vertex indicator in the real multilinear count. -/
def indicatorWeight {d : ℕ} (A : Finset (Point d)) (x : Point d) : ℝ :=
  if x ∈ A then 1 else 0

/-- Every configuration at positive integer squared scale would be a nontrivial similar copy. -/
theorem weightedCount_eq_zero_of_no_copy {K d R : ℕ} (Δ : Fin K → Point d)
    (N : ℕ) (hR : 0 < R) (A : Finset (Point d)) (hA : ¬HasSimilarCopy Δ A) :
    weightedCount Δ N R (fun _ ↦ indicatorWeight A) = 0 := by
  classical
  unfold weightedCount
  apply (div_eq_zero_iff).mpr (Or.inl ?_)
  apply sum_eq_zero
  intro n hn
  have hnpos : 0 < n := (pow_pos hR 2).trans_le (mem_Ico.mp hn).1
  apply sum_eq_zero
  intro z hz
  have hmiss : ∃ i, z i ∉ A := by
    by_contra! hall
    apply hA
    refine ⟨z, hall, n, by exact_mod_cast hnpos, ?_⟩
    intro i j
    exact_mod_cast (mem_configurationTuples.mp hz).2 i j
  obtain ⟨i, hi⟩ := hmiss
  rw [← prod_erase_mul univ (fun k ↦ indicatorWeight A (z k)) (mem_univ i)]
  simp [indicatorWeight, hi]

/-- The final sum over the K mixed terms in (9.1). Each term may be estimated separately. -/
theorem weightedCount_comparison_of_term_bounds {K d : ℕ} (Δ : Fin K → Point d)
    (N R : ℕ) (A : Finset (Point d)) (α ε : ℝ)
    (hterm : ∀ j < K, |weightedCount Δ N R
      (balancedInputs (fun _ ↦ indicatorWeight A) (fun _ _ ↦ α) j)| ≤ ε) :
    |weightedCount Δ N R (fun _ ↦ indicatorWeight A) -
      α^K * weightedCount Δ N R (fun _ _ ↦ 1)| ≤ K*ε := by
  have hs := weightedCount_scale_all Δ N R (fun _ _ ↦ 1) α
  simp only [mul_one] at hs
  rw [← hs, weightedCount_sub_eq_sum]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range K, ε := sum_le_sum fun j hj ↦ hterm j (mem_range.mp hj)
    _ = _ := by simp

end
end LottTheorems.Simplex
