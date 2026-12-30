import OddPowers.ModernKernel

/-! Counting the shift differences. Each nonzero absolute difference
occurs at most twice in a fixed row. -/

noncomputable section
open Finset Real CircleMethod
namespace OddPowers.Modern
open VMVT
variable {P q d k s : ℕ} {a : ℤ} {α : ℝ}

def row (k P U : ℕ) (α : ℝ) : ℝ :=
  U + 2 * (∑ m ∈ Icc 1 (k*P), expSumCap U (m*α))

theorem partial_row {U : ℕ} (α : ℝ) {A : Finset ℕ} (f : ℕ → ℕ)
    (hm : ∀ j ∈ A, f j ∈ Icc 1 (k*P)) (hi : Set.InjOn f ↑A)
    (b : ℕ → ℝ) (he : ∀ j ∈ A, b j = (f j:ℝ)*α ∨ b j = -((f j:ℝ)*α)) :
    (∑ j ∈ A, expSumCap U (b j)) ≤ ∑ m ∈ Icc 1 (k*P), expSumCap U (m*α) := by
  have hs : A.image f ⊆ Icc 1 (k*P) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact hm _ hj
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun m : ℕ => expSumCap U (m*α)) (fun _ _ _ => expSumCap_nonneg (by positivity) _))
  rw [sum_image hi]
  apply le_of_eq
  apply sum_congr rfl
  intro j hj
  rcases he _ hj with h|h
  · rw [h]
  rw [h,expSumCap_neg_right]

theorem row_bound (hk : 1 ≤ k) (U : ℕ) (α : ℝ) {h : ℕ} (hh : h ∈ Icc 1 P) :
    (∑ j ∈ Icc 1 P, expSumCap U (-(k:ℝ) * h * α - -(k:ℝ) * j * α))
      ≤ row k P U α := by
  let S := (Icc 1 P).erase h
  let b := fun j : ℕ => -(k:ℝ) * h * α - -(k:ℝ) * j * α
  let L := S.filter (fun j => j < h)
  let R := S.filter (fun j => ¬ j < h)
  have hL (j) (hj : j ∈ L) : j < h := (mem_filter.mp hj).2
  have hR (j) (hj : j ∈ R) : h < j ∧ j ≤ P := by
    obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
    obtain ⟨hj₃,hj₄⟩ := mem_erase.mp hj₁
    rw [mem_Icc] at hj₄
    omega
  have hu : h ≤ P := (mem_Icc.mp hh).2
  have hboundL : (∑ j ∈ L, expSumCap U (b j)) ≤
      ∑ m ∈ Icc 1 (k*P), expSumCap U (m*α) := by
    apply partial_row α (fun j => k*(h-j))
    · intro j hj
      have := hL _ hj
      exact mem_Icc.mpr ⟨Nat.mul_pos hk (by omega),Nat.mul_le_mul_left _ (by omega)⟩
    · intro i hi j hj he
      have := hL _ hi
      have := hL _ hj
      have := Nat.eq_of_mul_eq_mul_left hk he
      omega
    intro j hj
    right
    rw [Nat.cast_mul,Nat.cast_sub (hL _ hj).le]
    unfold b
    ring
  have hboundR : (∑ j ∈ R, expSumCap U (b j)) ≤
      ∑ m ∈ Icc 1 (k*P), expSumCap U (m*α) := by
    apply partial_row α (fun j => k*(j-h))
    · intro j hj
      have := hR _ hj
      exact mem_Icc.mpr ⟨Nat.mul_pos hk (by omega),Nat.mul_le_mul_left _ (by omega)⟩
    · intro i hi j hj he
      have := hR _ hi
      have := hR _ hj
      have := Nat.eq_of_mul_eq_mul_left hk he
      omega
    intro j hj
    left
    rw [Nat.cast_mul,Nat.cast_sub (hR _ hj).1.le]
    unfold b
    ring
  have hs : (∑ j ∈ L, expSumCap U (b j)) + (∑ j ∈ R, expSumCap U (b j)) =
      ∑ j ∈ S, expSumCap U (b j) := sum_filter_add_sum_filter_not _ _ _
  have he : (∑ j ∈ S, expSumCap U (b j)) + expSumCap U (b h) =
      ∑ j ∈ Icc 1 P, expSumCap U (b j) := sum_erase_add _ _ hh
  change (∑ j ∈ Icc 1 P, expSumCap U (b j)) ≤ _
  unfold row
  linarith [expSumCap_le_left U (b h)]

theorem second_moment (P r d s : ℕ) (α : ℝ) :
    (∑ u ∈ profiles s P d, ‖shiftSum P r d α u‖^2) ≤
      (box s P d).card * ((P:ℝ) * row (d+1) P (length s P d) α) := by
  rw [profiles,sum_product,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v _
  simp_rw [profile_kernel]
  apply (kernel_bound _ _ _ _).trans
  have he : (Icc 1 P).card = P := by simp [Nat.card_Icc]
  conv_rhs => lhs; rw [← he]
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro h hh
  simpa only [Nat.cast_add,Nat.cast_one] using
    row_bound (show 1 ≤ d+1 by omega) (length s P d) α hh

end OddPowers.Modern
end
