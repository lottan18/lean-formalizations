import GroupIntersective.Inheritance

/-! The coefficient and value bounds in Remark 4.2. -/
noncomputable section
open Polynomial Finset
namespace GroupIntersective
variable {h : ℤ[X]} (hi : IsIntersective h)

theorem auxiliary_degree {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (auxiliary hi ℓ).natDegree = h.natDegree := by
  have hs : (scale hi ℓ:ℤ) ≠ 0 := by exact_mod_cast (scale_pos hi ℓ).ne'
  rw [← natDegree_C_mul hs, ← auxiliary_spec hi hℓ, shifted,natDegree_comp,
    natDegree_C_add,natDegree_C_mul (by positivity),natDegree_X,mul_one]

def sumAbs (f : ℤ[X]) : ℤ := ∑ i ∈ range (f.natDegree+1), |f.coeff i|

theorem sumAbs_nonneg (f : ℤ[X]) : 0 ≤ sumAbs f := sum_nonneg fun _ _ => abs_nonneg _

theorem eval_bound (f : ℤ[X]) {x l : ℤ} (hl : 1 ≤ l) (hx : |x| ≤ l) :
    |f.eval x| ≤ sumAbs f * l^f.natDegree := by
  rw [eval_eq_sum_range, sumAbs, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul,abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (pow_le_pow_left₀ (abs_nonneg x) hx i).trans
    (pow_le_pow_right₀ hl (Nat.lt_succ_iff.mp (mem_range.mp hi)))

def coefficientConstant (h : ℤ[X]) : ℤ :=
  ∑ i ∈ range (h.natDegree+1), sumAbs (hasseDeriv i h)

theorem coefficientConstant_nonneg (h : ℤ[X]) : 0 ≤ coefficientConstant h :=
  sum_nonneg fun _ _ => sumAbs_nonneg _

/-- The coefficient formula obtained by the binomial expansion. -/
theorem scaled_coefficient {ℓ : ℕ} (hℓ : 0 < ℓ) (i : ℕ) :
    (scale hi ℓ:ℤ) * (auxiliary hi ℓ).coeff i =
      (hasseDeriv i h).eval (residue hi ℓ) * (ℓ:ℤ)^i := by
  rw [← coeff_C_mul, ← auxiliary_spec hi hℓ, ← taylor_coeff,
      ← comp_C_mul_X_coeff, taylor_apply, comp_assoc, add_comp, X_comp, C_comp, add_comm]
  rfl

theorem remark_4_2 (hk : 1 ≤ h.natDegree) {ℓ : ℕ} (hℓ : 0 < ℓ) (i : ℕ) :
    |(auxiliary hi ℓ).coeff i| ≤ coefficientConstant h * (ℓ:ℤ)^(h.natDegree-1) := by
  have hR := coefficientConstant_nonneg h
  have hp : 0 < (ℓ:ℤ) := by positivity
  rcases le_or_gt i h.natDegree with hle | hlt
  · have hr : |residue hi ℓ| ≤ (ℓ:ℤ) := by
      have ht := residue_bounds hi hℓ
      rw [abs_le]
      omega
    have hsum : sumAbs (hasseDeriv i h) ≤ coefficientConstant h :=
      single_le_sum (f:=fun i => sumAbs (hasseDeriv i h)) (fun _ _ => sumAbs_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le hle))
    apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ (scale hi ℓ:ℤ) * |(auxiliary hi ℓ).coeff i| :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast le_scale hi hℓ) (abs_nonneg _)
      _ = |(hasseDeriv i h).eval (residue hi ℓ)| * (ℓ:ℤ)^i := by
        have he := congrArg abs (scaled_coefficient hi hℓ i)
        simpa only [abs_mul,abs_pow,abs_of_pos hp,
          abs_of_pos (show 0 < (scale hi ℓ:ℤ) by exact_mod_cast scale_pos hi ℓ)] using he
      _ ≤ (coefficientConstant h * (ℓ:ℤ)^(h.natDegree-i)) * (ℓ:ℤ)^i :=
        mul_le_mul_of_nonneg_right ((eval_bound _ hp hr).trans
          (mul_le_mul hsum (pow_le_pow_right₀ hp (natDegree_hasseDeriv_le h i))
            (by positivity) hR)) (by positivity)
      _ = _ := by
        rw [mul_assoc,← pow_add, Nat.sub_add_cancel hle,mul_left_comm,← pow_succ',
          Nat.sub_add_cancel hk]
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [auxiliary_degree hi hℓ]), abs_zero]
    positivity

/-- The value at 1 used at the end of the iteration. -/
theorem auxiliary_one_bound (hk : 1 ≤ h.natDegree) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    |(auxiliary hi ℓ).eval 1| ≤ (h.natDegree+1:ℤ) * coefficientConstant h *
      (ℓ:ℤ)^(h.natDegree-1) := by
  rw [eval_eq_sum_range,auxiliary_degree hi hℓ]
  simp only [one_pow,mul_one]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => remark_4_2 hi hk hℓ i)).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

end GroupIntersective
