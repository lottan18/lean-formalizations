/- Adapted from The Formal Papers Authors, PaperLib.NumberTheory.Analytic.WeylSum.Differencing,
revision 73c76b4ba5589d4214cc55baeacc7d3984d29c86, Apache 2.0 (LICENSE-Apache-2.0).
The main estimate now allows arbitrary real coefficients below the leading term,
including the linear twists used to impose residue conditions. -/
module
public import GroupIntersective.RiceWeylBasic
import all GroupIntersective.RiceDifferencing
import GroupIntersective.RiceDivisor
public section
namespace CircleMethod
open Finset

def LowerTerms (k : ℕ) (α : ℝ) (Φ : ℤ → ℝ) :=
  ∃ c : ℕ → ℝ, Φ = fun n : ℤ => α * (n:ℝ)^k + ∑ i ∈ range k, c i * (n:ℝ)^i

theorem lower_constant {k j : ℕ} {α : ℝ} {Φ : ℤ → ℝ}
    (hΦ : LowerTerms k α Φ) (hj : j+1 = k) (h : Fin j → ℤ) :
    ∃ c : ℝ, ∀ m, iterFwdDiff h Φ m =
      iterFwdDiff h (fun n : ℤ => α * (n:ℝ)^(j+1)) m + c := by
  obtain ⟨b,hb⟩ := hΦ
  subst k Φ
  let f := fun (i : ℕ) (n : ℤ) => b i * (n:ℝ)^i
  refine ⟨∑ i ∈ range (j+1), iterFwdDiff h (f i) 0,fun m => ?_⟩
  rw [iterFwdDiff_add,iterFwdDiff_finset_sum h _ f]
  dsimp only
  congr 1
  apply sum_congr rfl
  intro i hi
  dsimp [f]
  have hle : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rcases hle.eq_or_lt with rfl|hlt
  · rw [iterFwdDiff_const_mul,iterFwdDiff_pow_eq_const]
  · rw [iterFwdDiff_const_mul,iterFwdDiff_pow_lt hlt]

theorem weyl_arbitrary_lower {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (P q : ℕ) (a : ℤ) (α : ℝ) (Φ : ℤ → ℝ),
      LowerTerms k α Φ →
      1 ≤ P → 1 ≤ q → q ≤ P ^ k → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        ‖phaseExpSum Φ (Finset.Icc 1 (P : ℤ))‖ ^ (2 ^ (k - 1)) ≤ C₁ * (P : ℝ) ^ ((2 ^ (k - 1) : ℕ) * (1 + ε)) *
          ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) := by
  set j : ℕ := k - 1
  have hj1 : 1 ≤ j := by omega
  have hjk : j + 1 = k := by omega
  set K₀ : ℕ := 2 ^ j; have hK₀_ge_k : k ≤ K₀ := hjk ▸ two_pow_ge_succ j
  have hj_pos : (0 : ℝ) < j := by positivity
  set δ₁ : ℝ := (K₀ : ℝ) * ε / (2 * (j : ℝ) ^ 2); set δ₂ : ℝ := (K₀ : ℝ) * ε / (2 * (k : ℝ))
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  obtain ⟨C_div, hC_div_pos, hC_div⟩ := RiceTauCeti.exists_pos_card_divisors_le_rpow hδ₁
  set A_div : ℝ := (2 * C_div) ^ j * (k.factorial : ℝ) ^ ((j : ℝ) * δ₁)
  set B_log : ℝ := 4 * (1 + δ₂⁻¹)
  set C_sum : ℝ := (j : ℝ) * (2 : ℝ) ^ (j - 1) + A_div * B_log * (3 * (k.factorial : ℝ) + 1)
  set C₁ : ℝ := max 1 ((2 : ℝ) ^ (K₀ - k) * C_sum)
  refine ⟨C₁, le_max_left _ _, fun P q a α Φ hΦ hP hq hqPk hcop hα ↦ ?_⟩
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP; have hP1 : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set W : ℝ := (q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k; have hW_pos : 0 < W := by positivity
  have hdiff := weyl_differencing_bound (P := P) hj1 (J:=Finset.Icc 1 (P:ℤ)) (Finset.Subset.refl _) Φ
  set Box : Finset (Fin j → ℤ) := Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P
  have hinner_cap : ∀ h ∈ Box,
      ‖∑ m ∈ shiftedInter (Finset.Icc 1 (P : ℤ)) h, stdExp (iterFwdDiff h Φ m)‖ ≤
        Real.expSumCap (P : ℝ) (((k.factorial * ∏ r : Fin j, (h r).natAbs : ℕ) : ℝ) * α) := by
    intro h _; obtain ⟨c_h, hc_h⟩ := iterFwdDiff_pow_succ j h
    obtain ⟨c,he⟩ := lower_constant hΦ hjk h
    have hlin : ∀ m : ℤ, iterFwdDiff h Φ m =
        (m : ℝ) * (((k.factorial : ℤ) * ∏ r : Fin j, h r : ℤ) * α) + (α * c_h + c) := fun m ↦ by
      have h1 := congrFun (iterFwdDiff_const_mul h α (fun n : ℤ ↦ (n : ℝ) ^ (j + 1))) m
      rw [he m,h1,hc_h m,hjk]
      push_cast; ring
    simp_rw [hlin]; refine (norm_sum_shiftedInter_Icc_le P h _ (α * c_h + c)).trans (le_of_eq ?_)
    set Z : ℤ := (k.factorial : ℤ) * ∏ r : Fin j, h r
    have hZ_abs : Z.natAbs = k.factorial * ∏ r : Fin j, (h r).natAbs := by
      dsimp [Z]; rw [Int.natAbs_mul, Int.natAbs_natCast, int_natAbs_prod]
    rw [← hZ_abs]; set mZ : ℕ := Z.natAbs; rcases Int.natAbs_eq Z with hpos | hneg
    · have hcastZ : (Z : ℝ) = (mZ : ℝ) :=
        (congrArg Int.cast hpos).trans (Int.cast_natCast mZ)
      rw [hcastZ]
    · have hcastZ : (Z : ℝ) = -(mZ : ℝ) :=
        (congrArg Int.cast hneg).trans (by rw [Int.cast_neg, Int.cast_natCast])
      rw [hcastZ, neg_mul, Real.expSumCap_neg_right]
  set S₀ : Finset (Fin j → ℤ) := Box.filter fun h ↦ (∏ r : Fin j, (h r).natAbs) = 0
  set S₁ : Finset (Fin j → ℤ) := Box.filter fun h ↦ (∏ r : Fin j, (h r).natAbs) ≠ 0
  have hBox_union : Box = S₀ ∪ S₁ := by
    ext h; simp only [Box, S₀, S₁, Finset.mem_union, Finset.mem_filter]; tauto
  have hBox_disj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun _ h₀ h₁ ↦
    (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₀).2
  have hS₀_bound : ∑ h ∈ S₀,
        Real.expSumCap (P : ℝ) (((k.factorial * ∏ r : Fin j, (h r).natAbs : ℕ) : ℝ) * α) ≤
      ((j : ℝ) * (2 : ℝ) ^ (j - 1)) * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) * W := by
    have hK₀_pos : (0 : ℝ) < K₀ := by positivity
    have hPk1 : (P : ℝ) ^ j ≤ (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) * W := by
      have hPk : (P : ℝ) ^ j = (P : ℝ) ^ k * (P : ℝ)⁻¹ := by
        rw [show (P : ℝ) ^ k = (P : ℝ) ^ j * P by rw [← pow_succ, hjk], mul_assoc,
          mul_inv_cancel₀ hP_pos.ne', mul_one]
      have hinv_le : (P : ℝ)⁻¹ ≤ W := by
        dsimp [W]; linarith [inv_nonneg.mpr hq_pos.le, show 0 ≤ (q : ℝ) / (P : ℝ) ^ k by positivity]
      have hrpow_ge : (P : ℝ) ^ k ≤ (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) :=
        (Real.rpow_natCast (P : ℝ) k).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith [mul_pos hK₀_pos hε]))
      exact (hPk ▸ mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right hrpow_ge hW_pos.le)
    have hj_pow : (2 * (P : ℝ)) ^ (j - 1) * (P : ℝ) = (2 : ℝ) ^ (j - 1) * (P : ℝ) ^ j := by
      rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hj1]
    exact (Finset.sum_le_sum fun _ _ ↦ Real.expSumCap_le_left _ _).trans
      ((by simp : _ = (S₀.card : ℝ) * P).trans_le
        ((mul_le_mul_of_nonneg_right (card_piFinset_zero_prod_le P) hP_pos.le).trans
          ((by linear_combination (j : ℝ) * hj_pow : _ =
            ((j : ℝ) * (2 : ℝ) ^ (j - 1)) * (P : ℝ) ^ j).trans_le
            ((mul_le_mul_of_nonneg_left hPk1 (by positivity)).trans_eq (by ring)))))
  have hS₁_bound : ∑ h ∈ S₁,
        Real.expSumCap (P : ℝ) (((k.factorial * ∏ r : Fin j, (h r).natAbs : ℕ) : ℝ) * α) ≤
      (A_div * B_log * (3 * (k.factorial : ℝ) + 1)) * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) * W := by
    have hjδ₁ : (j : ℝ) * ((j : ℝ) * δ₁) = (K₀ : ℝ) * ε / 2 := by
      dsimp [δ₁]; field_simp [hj_pos.ne']
    have hfib := weyl_fiber_sum_le (j := j) (k := k) hδ₁ hP hC_div_pos hC_div α; rw [hjδ₁] at hfib
    have hcap := weyl_cap_sum_le hk hP hq hqPk hε hcop hα
    have hrpow_comb : (P : ℝ) ^ ((K₀ : ℝ) * ε / 2) * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε / 2) =
        (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) := by rw [← Real.rpow_add hP_pos]; congr 1; ring
    exact (hfib.trans (mul_le_mul_of_nonneg_left hcap (by positivity))).trans_eq
      (by linear_combination (A_div * B_log * (3 * (k.factorial : ℝ) + 1)) * W * hrpow_comb)
  have hre_le_box :
      (∑ h ∈ Box, ∑ m ∈ shiftedInter (Finset.Icc 1 (P : ℤ)) h, stdExp (iterFwdDiff h Φ m)).re ≤
        C_sum * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) * W := by
    refine ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum hinner_cap))).trans ?_
    rw [hBox_union, Finset.sum_union hBox_disj]
    dsimp [C_sum]; linarith [add_le_add hS₀_bound hS₁_bound]
  have hexp_sub : 2 ^ j - j - 1 = K₀ - k := by dsimp [K₀]; omega
  have hP_exp : (P : ℝ) ^ (K₀ - k) * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) =
      (P : ℝ) ^ ((K₀ : ℝ) * (1 + ε)) := by
    rw [← Real.rpow_natCast (P : ℝ) (K₀ - k), ← Real.rpow_add hP_pos, Nat.cast_sub hK₀_ge_k]
    congr 1; ring
  have hdiff' : ‖phaseExpSum Φ (Finset.Icc 1 (P : ℤ))‖ ^ K₀ ≤ ((2 * (P : ℝ)) ^ (K₀ - k)) *
      (∑ h ∈ Box, ∑ m ∈ shiftedInter (Finset.Icc 1 (P : ℤ)) h,
        stdExp (iterFwdDiff h Φ m)).re := by rw [← hexp_sub]; exact hdiff
  refine (hdiff'.trans (mul_le_mul_of_nonneg_left hre_le_box (by positivity))).trans ?_
  rw [show ((2 * (P : ℝ)) ^ (K₀ - k)) * (C_sum * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) * W) =
      ((2 : ℝ) ^ (K₀ - k) * C_sum) * ((P : ℝ) ^ (K₀ - k) * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε)) * W
    by rw [mul_pow]; ring, hP_exp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hW_pos.le


end CircleMethod
