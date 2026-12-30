import FunctionFieldBourgain.Decomposition

/-! Proposition 8.1. Uniform square summability of the error multiplier,
then Plancherel on each finite set of scales. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {r : ι → ℕ}
  {A t B z E u : ℝ≥0∞}

def errorConstant (E u A t B z : ℝ≥0∞) :=
  (E * sqrtE (1-u^2)⁻¹ + (1-z)⁻¹ * (B*A*sqrtE (1-t^2)⁻¹))^2

theorem minor_bound (hm : MinorDecay F r E u) (α : ι → Torus F) (v : Finset ℕ)
    (hv : ∀ n ∈ v, 0 < n) :
    ∑ n ∈ v, ‖minorSymbol r n α‖ₑ^2 ≤ (E * sqrtE (1-u^2)⁻¹)^2 := by
  rw [mul_pow,sq_sqrtE,← ENNReal.tsum_geometric]
  apply le_trans _ (mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum v) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  rw [← pow_mul,mul_comm 2,pow_mul,← mul_pow]
  unfold minorSymbol
  split
  · simp
  · exact ENNReal.pow_le_pow_left (hm n (hv n hn) α (by assumption))

theorem frames_bound (hr : ∀ i, 0 < r i)
    (ho : OscillatoryDecay F r A t) (hg : GaussDecay F r B z)
    (α : ι → Torus F) (v : Finset ℕ) (M : ℕ) :
    sqrtE (∑ n ∈ v, ‖∑ s ∈ range M, frameSymbol r s n α‖ₑ^2) ≤
    (1-z)⁻¹ * (B*A*sqrtE (1-t^2)⁻¹) := by
  apply le_trans _ (le_trans (minkowski_many (range M) v
    (fun s n => ‖frameSymbol r s n α‖ₑ)) ?_)
  · exact sqrtE_mono (sum_le_sum fun n _ => ENNReal.pow_le_pow_left (enorm_sum_le _ _))
  · rw [← ENNReal.tsum_geometric]
    apply le_trans _ (mul_le_mul_of_nonneg_right (ENNReal.sum_le_tsum (range M)) (by positivity))
    rw [sum_mul]
    apply sum_le_sum
    intro s _
    apply (sqrtE_mono (frame_bound hr ho hg s α v)).trans
    rw [show (B*z^s*A)^2 * (1-t^2)⁻¹ = (z^s * (B*A*sqrtE (1-t^2)⁻¹))^2 by
      rw [mul_pow _ (_ * sqrtE _),mul_pow _ (sqrtE _),sq_sqrtE]; ring,sqrtE_sq]

theorem error_bound (hr : ∀ i, 0 < r i) (hm : MinorDecay F r E u)
    (ho : OscillatoryDecay F r A t) (hg : GaussDecay F r B z)
    (α : ι → Torus F) (v : Finset ℕ) (hv : ∀ n ∈ v, 0 < n) (M : ℕ) :
    ∑ n ∈ v, ‖minorSymbol r n α + ∑ s ∈ range M, frameSymbol r s n α‖ₑ^2 ≤
      errorConstant E u A t B z := by
  let f (n) := minorSymbol r n α
  let g (n) := ∑ s ∈ range M, frameSymbol r s n α
  have h₁ := sqrtE_mono (minor_bound hm α v hv)
  rw [sqrtE_sq] at h₁
  have h₂ := frames_bound hr ho hg α v M
  have hh := ENNReal.pow_le_pow_left (n:=2) ((sqrtE_minkowski v (fun n => ‖f n‖ₑ)
    (fun n => ‖g n‖ₑ)).trans (add_le_add h₁ h₂))
  rw [sq_sqrtE] at hh
  exact (sum_le_sum fun n _ => ENNReal.pow_le_pow_left (enorm_add_le (f n) (g n))).trans hh

theorem outermajorreduction (hr : ∀ i, 0 < r i) (hm : MinorDecay F r E u)
    (ho : OscillatoryDecay F r A t) (ha : GaussDecay F r B z)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) :
    ∑' n, mass (discreteAvg r g (n+1) - majorModel r g (n+1)) ≤
    errorConstant E u A t B z * mass g := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let v := s.image Nat.succ
  have hv (n) (hn : n ∈ v) : 0 < n := by
    obtain ⟨_,_,rfl⟩ := mem_image.mp hn
    exact Nat.succ_pos _
  obtain ⟨M,hM⟩ := exists_nat_subset_range v
  let f (n) := discreteAvg r g n - majorModel r g n
  have hf (n) : HasFiniteSupport (f n) := (discrete_finite _ _ hg).sub (model_finite _ _ hg)
  rw [← sum_image (s:=s) (f:=fun n => mass (f n)) Nat.succ_injective.injOn]
  apply hat_family_le v hg hf
  intro α
  apply le_trans _ (mul_le_mul_of_nonneg_right (error_bound hr hm ho ha α v hv M) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro n hn
  unfold f
  rw [decomposition hr (mem_range.mp (hM hn)).le hg,enorm_mul,mul_pow]

end FunctionFieldBourgain
