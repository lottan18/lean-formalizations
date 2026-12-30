import GroupIntersective.Coefficient

/-! Section 4, Lemma 4.3 (Rice). The normalized lower coefficients
are uniformly bounded in ℓ. -/
noncomputable section
open Polynomial Finset
namespace GroupIntersective
variable {h : ℤ[X]} (hi : IsIntersective h)

theorem scale_leading {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (scale hi ℓ:ℤ) * (auxiliary hi ℓ).leadingCoeff = h.leadingCoeff * (ℓ:ℤ)^h.natDegree := by
  rw [leadingCoeff,auxiliary_degree hi hℓ,scaled_coefficient hi hℓ,
    hasseDeriv_natDegree_eq_C,eval_C]

theorem auxiliary_leading_pos {ℓ : ℕ} (hℓ : 0 < ℓ) (ha : 0 < h.leadingCoeff) :
    0 < (auxiliary hi ℓ).leadingCoeff := by
  have he := scale_leading hi hℓ
  exact pos_of_mul_pos_right (he.symm ▸ (mul_pos ha (by positivity))) (by positivity)

theorem lower_coefficient {ℓ : ℕ} (hℓ : 0 < ℓ) (ha : 0 < h.leadingCoeff)
    {i : ℕ} (hle : i ≤ h.natDegree) :
    |(auxiliary hi ℓ).coeff i| ≤ coefficientConstant h * (auxiliary hi ℓ).leadingCoeff := by
  have hR := coefficientConstant_nonneg h
  have hp : 0 < (ℓ:ℤ) := by positivity
  have hs : 0 < (scale hi ℓ:ℤ) := by exact_mod_cast scale_pos hi ℓ
  have hr : |residue hi ℓ| ≤ (ℓ:ℤ) := by
    have ht := residue_bounds hi hℓ
    rw [abs_le]
    omega
  have hsum : sumAbs (hasseDeriv i h) ≤ coefficientConstant h :=
    single_le_sum (f:=fun i => sumAbs (hasseDeriv i h)) (fun _ _ => sumAbs_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le hle))
  apply le_of_mul_le_mul_left _ hs
  rw [mul_left_comm (scale hi ℓ:ℤ) (coefficientConstant h),scale_leading hi hℓ,
    ← abs_of_pos hs,← abs_mul,scaled_coefficient hi hℓ,abs_mul,abs_pow,abs_of_pos hp]
  calc
    _ ≤ (coefficientConstant h * (ℓ:ℤ)^(h.natDegree-i)) * (ℓ:ℤ)^i :=
      mul_le_mul_of_nonneg_right ((eval_bound _ hp hr).trans
        (mul_le_mul hsum (pow_le_pow_right₀ hp (natDegree_hasseDeriv_le h i))
          (by positivity) hR)) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel hle]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (by positivity) (show 1 ≤ h.leadingCoeff by omega)) hR

private theorem root_gap {y z R : ℝ} {k : ℕ} (hk : 0 < k) (hy : 0 < y)
    (hz : 0 < z) (hr : 0 ≤ R)
    (he : |y^k-z^k| ≤ R * (max 1 y)^(k-1)) :
    |y-z| ≤ R+1 := by
  have hg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ u) (h1 : 1 ≤ u)
      (h' : |u^k-v^k| ≤ R * (max 1 v)^(k-1) ∨ |u^k-v^k| ≤ R * (max 1 u)^(k-1)) :
      u-v ≤ R := by
    have hb : |u^k-v^k| ≤ R * u^(k-1) := by
      rcases h' with h'|h'
      · exact h'.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (max_le h1 hvu) _) hr)
      · rwa [max_eq_right h1] at h'
    apply le_of_mul_le_mul_right _ (pow_pos hu (k-1))
    rw [sub_mul,← pow_succ',Nat.sub_add_cancel hk]
    refine le_trans ?_ ((le_abs_self _).trans hb)
    apply sub_le_sub_left
    have hv' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvu (k-1)) hv.le
    rwa [← pow_succ',Nat.sub_add_cancel hk] at hv'
  rcases le_total y z with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    rcases le_total z 1 with ht|ht
    · linarith
    have h' := hg hz hy h ht (Or.inl (by rwa [abs_sub_comm]))
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rcases le_total y 1 with ht|ht
    · linarith
    linarith [hg hy hz h ht (Or.inr he)]

/-- Rice's endpoint comparison with an explicit error constant. -/
theorem lemma_4_3 (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : aeval y (auxiliary hi ℓ) = x) :
    |y - (x / (auxiliary hi ℓ).leadingCoeff)^((1:ℝ)/h.natDegree)| ≤
      (h.natDegree:ℝ) * coefficientConstant h + 1 := by
  let k := h.natDegree
  let f := auxiliary hi ℓ
  let b := (f.leadingCoeff:ℝ)
  have hb : 0 < b := by unfold b f; exact_mod_cast auxiliary_leading_pos hi hℓ ha
  have hR : 0 ≤ (coefficientConstant h:ℝ) := by exact_mod_cast coefficientConstant_nonneg h
  have hk' : 0 < k := by dsimp [k]; omega
  have hs : x - b*y^k = ∑ i ∈ range k, (f.coeff i:ℝ) * y^i := by
    rw [← he,aeval_eq_sum_range,auxiliary_degree hi hℓ,sum_range_succ]
    simp only [zsmul_eq_mul, b, f, leadingCoeff, auxiliary_degree hi hℓ, k, add_sub_cancel_right]
  have hsmall : |x - b*y^k| ≤ (k:ℝ)*((coefficientConstant h:ℝ)*b*(max 1 y)^(k-1)) := by
    rw [hs,← card_range k,← nsmul_eq_mul,← sum_const, card_range]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi' => ?_)
    have hil := mem_range.mp hi'
    rw [abs_mul,abs_pow,abs_of_pos hy]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · unfold b f; exact_mod_cast lower_coefficient hi hℓ ha hil.le
    · exact (pow_le_pow_left₀ hy.le (le_max_right 1 y) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  refine root_gap hk' hy (by positivity) (by positivity) ?_
  rw [one_div,Real.rpow_inv_natCast_pow (by positivity) hk'.ne',abs_sub_comm]
  apply le_of_mul_le_mul_right _ hb
  rw [← abs_of_pos hb,← abs_mul,sub_mul,abs_of_pos hb,div_mul_cancel₀ _ hb.ne',mul_comm _ b]
  exact hsmall.trans_eq (by ring)

end GroupIntersective
