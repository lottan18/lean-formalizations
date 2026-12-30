import OddPowers.ModernDelta

/-! Fourier completion with a uniform majorant for all intervals. -/

noncomputable section
open Finset Real CircleMethod
namespace OddPowers.Modern
variable {P q d k s : ℕ} {a : ℤ} {α : ℝ}

def band (P r l u : ℕ) : ℂ := ∑ y ∈ Icc l u, stdExp (y * (-((r:ℝ)/P)))

def twist (P r : ℕ) (z : ℕ → ℂ) : ℂ := ∑ x ∈ Icc 1 P, stdExp (x * ((r:ℝ)/P)) * z x

def cap (P r : ℕ) : ℝ := expSumCap P (r * ((1:ℝ)/P))

theorem cap_nonneg (P r : ℕ) : 0 ≤ cap P r := expSumCap_nonneg (by positivity) _

theorem inversion {l u : ℕ} (hl : 1 ≤ l) (hu : u ≤ P) (z : ℕ → ℂ) :
    (∑ r ∈ Icc 1 P, band P r l u * twist P r z) = P * ∑ y ∈ Icc l u, z y := by
  unfold band
  simp_rw [sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro y hy
  have hy' : y ∈ Icc 1 P := Icc_subset_Icc hl hu hy
  unfold twist
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ Icc 1 P, (if x = y then (P:ℂ) else 0) * z x := by
      apply sum_congr rfl
      intro x hx
      rw [← delta hx hy',sum_mul]
      apply sum_congr rfl
      intro r _
      rw [← mul_assoc,← stdExp_add]
      congr 2
      ring
    _ = _ := by simp [ite_mul,hy']

theorem interval {l u : ℕ} (hl : 1 ≤ l) (hu : u ≤ P) (z : ℕ → ℂ) :
    P * ‖∑ y ∈ Icc l u, z y‖ ≤ ∑ r ∈ Icc 1 P, cap P r * ‖twist P r z‖ := by
  have h := norm_sum_le (Icc 1 P) (fun r => band P r l u * twist P r z)
  rw [inversion hl hu,norm_mul,Complex.norm_natCast] at h
  refine h.trans (sum_le_sum ?_)
  intro r _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (geometric hl hu _).trans
  rw [expSumCap_neg_right,cap,mul_one_div]

theorem total_cap (hP : 1 ≤ P) :
    (∑ r ∈ Icc 1 P, cap P r) ≤ 24 * P * (1+log P) := by
  have ht := sum_Icc_expSumCap_const_le (a:=1) (α:=1/(P:ℝ)) (Y:=P)
    hP hP (by positivity) (isCoprime_one_left)
    (by rw [Int.cast_one,sub_self,abs_zero]; positivity)
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr hP
  rw [mul_div_cancel_right₀ _ hp.ne'] at ht
  have := mul_nonneg hp.le (log_nonneg (Nat.one_le_cast.mpr hP))
  exact ht.trans (by linarith)

theorem completion {ι : Type} (A : Finset ι) (hP : 1 ≤ P)
    (l u : ι → ℕ) (hl : ∀ i ∈ A, 1 ≤ l i) (hu : ∀ i ∈ A, u i ≤ P) (z : ι → ℕ → ℂ) :
    ∃ r ∈ Icc 1 P, (∑ i ∈ A, ‖∑ y ∈ Icc (l i) (u i), z i y‖) ≤
      24 * (1+log P) * ∑ i ∈ A, ‖twist P r (z i)‖ := by
  let F r := ∑ i ∈ A, ‖twist P r (z i)‖
  obtain ⟨r,hr,hm⟩ := exists_max_image (Icc 1 P) F (nonempty_Icc.mpr hP)
  refine ⟨r,hr,?_⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hP : 0 < (P:ℝ))
  rw [mul_sum]
  apply (sum_le_sum fun i hi => interval (hl i hi) (hu i hi) (z i)).trans
  rw [sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ b ∈ Icc 1 P, cap P b * F r :=
      sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hm b hb) (cap_nonneg _ _)
    _ ≤ 24 * P * (1+log P) * F r := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (total_cap hP) (by unfold F; positivity)
    _ = _ := by unfold F; ring

end OddPowers.Modern
end
