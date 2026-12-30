import FunctionFieldBourgain.Oscillation

/-! Section 5. Triangle inequality and stability under square-summable errors. -/
noncomputable section
namespace FunctionFieldBourgain
open MeasureTheory Finset
open scoped ENNReal

def sqrtE (x : ℝ≥0∞) := x ^ ((1:ℝ)/2)

theorem sqrtE_sq (x : ℝ≥0∞) : sqrtE (x^2) = x := by
  unfold sqrtE
  rw [← ENNReal.rpow_natCast_mul]
  norm_num

theorem sq_sqrtE (x : ℝ≥0∞) : sqrtE x ^ 2 = x := by
  unfold sqrtE
  rw [← ENNReal.rpow_mul_natCast]
  norm_num

theorem sqrtE_mono : Monotone sqrtE := fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num)

theorem sqrtE_add_le (a b : ℝ≥0∞) : sqrtE (a+b) ≤ sqrtE a + sqrtE b := by
  conv_rhs => rw [← sqrtE_sq (sqrtE a + sqrtE b)]
  apply sqrtE_mono
  rw [add_sq,sq_sqrtE,sq_sqrtE]
  exact add_le_add_left le_self_add _

theorem enorm_diff_le {l r n : ℕ} {z : ℕ → ℂ} (hl : l ≤ n) (hr : n ≤ r) :
    ‖z n - z r‖ₑ ≤ sqrtE (block l r z) := by
  rw [← sqrtE_sq ‖z n - z r‖ₑ]
  exact sqrtE_mono (block_dominate hl hr)

theorem block_add_le (l r : ℕ) (a b : ℕ → ℂ) :
    block l r (a+b) ≤ (sqrtE (block l r a) + sqrtE (block l r b))^2 := by
  refine iSup₂_le fun n hn => ?_
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
  apply pow_le_pow_left₀ (by positivity)
  simp only [Pi.add_apply,add_sub_add_comm]
  exact (enorm_add_le _ _).trans (add_le_add (enorm_diff_le h₁ h₂.le) (enorm_diff_le h₁ h₂.le))

theorem sqrtE_minkowski {ι : Type*} (s : Finset ι) (f g : ι → ℝ≥0∞) :
    sqrtE (∑ i ∈ s, (f i + g i)^2) ≤
    sqrtE (∑ i ∈ s, f i ^ 2) + sqrtE (∑ i ∈ s, g i ^ 2) := by
  have h := ENNReal.Lp_add_le s f g (p:=(2:ℕ)) (by norm_num)
  simp only [ENNReal.rpow_two,Nat.cast_ofNat] at h
  exact h

theorem oscTriangle (τ : Times) (m : ℕ) (a b : ℕ → ℂ) :
    sqrtE (oscillation τ m (a+b)) ≤ sqrtE (oscillation τ m a) + sqrtE (oscillation τ m b) := by
  apply le_trans (sqrtE_mono (sum_le_sum (fun j _ => block_add_le (τ.t j) (τ.t (j+1)) a b)))
  apply (sqrtE_minkowski _ (fun j => sqrtE (block (τ.t j) (τ.t (j+1)) a))
    (fun j => sqrtE (block (τ.t j) (τ.t (j+1)) b))).trans
  simp only [sq_sqrtE,oscillation,le_refl]

/-- A square-summable error has controlled oscillation. The two contributions
come from the disjoint half-open intervals and their distinct right endpoints. -/
theorem osc_error (τ : Times) (m : ℕ) (a : ℕ → ℂ) :
    oscillation τ m a ≤ 8 * ∑' n : ℕ, ‖a (n+1)‖ₑ^2 := by
  let f (n : ℕ) := ‖a n‖ₑ^2
  let S := ∑' n : ℕ, f (n+1)
  have hsum (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) : ∑ n ∈ s, f n ≤ S := by
    let t := s.image Nat.pred
    apply le_trans _ (ENNReal.sum_le_tsum (f:=fun n => f (n+1)) t)
    rw [show t = s.image Nat.pred from rfl, sum_image (fun x hx y hy he => by
      exact Nat.pred_inj (hs x hx) (hs y hy) he)]
    exact le_of_eq (sum_congr rfl fun n hn => congrArg f (Nat.succ_pred_eq_of_pos (hs n hn)).symm)
  have h₁ (k : ℕ) : ∑ j ∈ range k, ∑ n ∈ Ico (τ.t j) (τ.t (j+1)), f n =
      ∑ n ∈ Ico (τ.t 0) (τ.t k), f n := by
    induction k with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,ih,sum_Ico_consecutive f (τ.strict.monotone (Nat.zero_le _))
        (τ.strict.monotone (Nat.le_succ i))]
  have h₂ : ∑ j ∈ range m, f (τ.t (j+1)) ≤ S := by
    have hi : Function.Injective (fun i => τ.t (i+1)) :=
      fun _ _ h => Nat.succ.inj (τ.strict.injective h)
    rw [← sum_image (f:=f) hi.injOn]
    exact hsum _ fun n hn => by obtain ⟨j,_,rfl⟩ := mem_image.mp hn; exact τ.pos _
  calc oscillation τ m a
    _ ≤ ∑ j ∈ range m, 4*((∑ n ∈ Ico (τ.t j) (τ.t (j+1)), f n)+f (τ.t (j+1))) := by
      apply sum_le_sum
      intro j _
      refine iSup₂_le fun n hn => (enorm_sub_sq_le _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (single_le_sum (f:=f) (fun _ _ => by positivity) hn) _) (by positivity)
    _ ≤ 4 * (S+S) := by
      rw [← mul_sum,sum_add_distrib,h₁ m]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (hsum _ fun _ h => (τ.pos 0).trans_le (mem_Ico.mp h).1) h₂) (by positivity)
    _ = 8 * S := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem equivalenceOscLemma {A B : ℕ → Ω → ℂ} {C D : ℝ≥0∞}
    (hA : ∀ n, AEMeasurable (A n) μ) (hB : ∀ n, AEMeasurable (B n) μ)
    (he : (∑' n, energy μ (A (n+1) - B (n+1))) ≤ C)
    (ho : OscBound μ B D) : OscBound μ A (4 * (8*C + D)) := by
  intro τ m
  let f (n : ℕ) x := ‖A (n+1) x - B (n+1) x‖ₑ^2
  have hf (n) : AEMeasurable (f n) μ := ((hA _).sub (hB _)).enorm.pow_const _
  let b (x : Ω) := oscillation τ m fun n => B n x
  have hb : AEMeasurable b μ := osc_meas hB _ _
  have hs : AEMeasurable (fun x => 8 * ∑' n, f n x) μ :=
    aemeasurable_const.mul (AEMeasurable.tsum hf)
  calc ∫⁻ x, oscillation τ m (fun n => A n x) ∂μ
    _ ≤ ∫⁻ x, 4 * (8 * (∑' n, f n x) + b x) ∂μ := by
      apply lintegral_mono
      intro x
      let a' (n) := A n x
      let b' (n) := B n x
      have ht := oscTriangle τ m (a'-b') b'
      rw [sub_add_cancel] at ht
      have hh := pow_le_pow_left₀ (by positivity) ht 2
      rw [sq_sqrtE] at hh
      apply hh.trans
      have h : ∀ u v : ℝ≥0∞, (u+v)^2 ≤ 4*(u^2+v^2) := by
        intro u v
        have H := add_le_add (le_max_left u v) (le_max_right u v)
        rw [← two_mul] at H
        apply (pow_le_pow_left₀ (by positivity) H 2).trans
        rw [mul_pow,show (2:ℝ≥0∞)^2 = 4 by norm_num]
        by_cases hu : u ≤ v
        · rw [max_eq_right hu]; gcongr; exact le_add_self
        · rw [max_eq_left (le_of_not_ge hu)]; gcongr; exact le_self_add
      apply (h _ _).trans
      rw [sq_sqrtE,sq_sqrtE]
      exact mul_le_mul_of_nonneg_left (add_le_add_left (osc_error τ m (a'-b')) _) (by positivity)
    _ ≤ _ := by
      have hh : AEMeasurable (fun x => 8 * (∑' n, f n x) + b x) μ := hs.add hb
      rw [lintegral_const_mul'' _ hh,lintegral_add_left' hs,
        lintegral_const_mul'' _ (AEMeasurable.tsum hf), lintegral_tsum hf]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) (ho τ m)) (by positivity)

end FunctionFieldBourgain
