/-
Adapted from The Formal Papers Authors, PaperLib.NumberTheory.Analytic.WeylSum.Differencing
(commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86), available under Apache-2.0.
Changes: introduce the real linear twist, cancel it after differencing, specialize to cubes.
-/
module
public import PaperLib.NumberTheory.Analytic.WeylSum.Basic
import all PaperLib.NumberTheory.Analytic.WeylSum.Differencing
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

public section
namespace CircleMethod

/-- The sum from 1 to P with leading coefficient α and real linear coefficient ξ. -/
noncomputable def twistedPowerSum (k P : ℕ) (α ξ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 P, stdExp (α * (n : ℝ)^k + ξ * n)

private lemma norm_twistedPowerSum_le (k P : ℕ) (α ξ : ℝ) :
    ‖twistedPowerSum k P α ξ‖ ≤ P := by
  unfold twistedPowerSum
  exact (norm_sum_le _ _).trans (by simp)

/-- After two or more differences a real linear twist vanishes identically. -/
theorem iterFwdDiff_add_linear_twist {j : ℕ} (hj : 2 ≤ j) (h : Fin j → ℤ) (Φ : ℤ → ℝ) (ξ : ℝ) :
    iterFwdDiff h (fun m ↦ Φ m + ξ * m) = iterFwdDiff h Φ := by
  have hlin : iterFwdDiff h (fun n : ℤ ↦ (n : ℝ)) = fun _ ↦ (0 : ℝ) := by
    simpa using iterFwdDiff_pow_lt (d := 1) (by omega : 1 < j) h
  rw [iterFwdDiff_add, iterFwdDiff_const_mul, hlin]
  simp

private lemma twisted_pow_bound_of_q_le {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (P q : ℕ) (a : ℤ) (α ξ : ℝ),
      1 ≤ P → 1 ≤ q → q ≤ P ^ k → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        ‖twistedPowerSum k P α ξ‖ ^ (2 ^ (k - 1)) ≤ C₁ * (P : ℝ) ^ ((2 ^ (k - 1) : ℕ) * (1 + ε)) *
          ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) := by
  set j : ℕ := k - 1
  have hj1 : 1 ≤ j := by omega
  have hjk : j + 1 = k := by omega
  set K₀ : ℕ := 2 ^ j; have hK₀_ge_k : k ≤ K₀ := hjk ▸ two_pow_ge_succ j
  have hj_pos : (0 : ℝ) < j := by positivity
  set δ₁ : ℝ := (K₀ : ℝ) * ε / (2 * (j : ℝ) ^ 2); set δ₂ : ℝ := (K₀ : ℝ) * ε / (2 * (k : ℝ))
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  obtain ⟨C_div, hC_div_pos, hC_div⟩ := TauCeti.exists_pos_card_divisors_le_rpow hδ₁
  set A_div : ℝ := (2 * C_div) ^ j * (k.factorial : ℝ) ^ ((j : ℝ) * δ₁)
  set B_log : ℝ := 4 * (1 + δ₂⁻¹)
  set C_sum : ℝ := (j : ℝ) * (2 : ℝ) ^ (j - 1) + A_div * B_log * (3 * (k.factorial : ℝ) + 1)
  set C₁ : ℝ := max 1 ((2 : ℝ) ^ (K₀ - k) * C_sum)
  refine ⟨C₁, le_max_left _ _, fun P q a α ξ hP hq hqPk hcop hα ↦ ?_⟩
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP; have hP1 : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set W : ℝ := (q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k; have hW_pos : 0 < W := by positivity
  set Φ : ℤ → ℝ := fun m ↦ α * (m : ℝ) ^ k
  have hweyl_eq : twistedPowerSum k P α ξ = phaseExpSum (fun m ↦ Φ m + ξ * m) (Finset.Icc 1 (P : ℤ)) := by
    rw [twistedPowerSum, phaseExpSum_def]
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ)
      (fun m hm ↦ by
        rw [Finset.mem_Icc] at hm ⊢; exact ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h) ?_ fun m _ ↦ by simp [Φ]
    intro z hz; rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Icc] at hz
    exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      Int.toNat_of_nonneg (by omega)⟩
  have hdiff := weyl_differencing_bound (P := P) hj1 (Finset.Subset.refl _) (fun m ↦ Φ m + ξ * m)
  rw [← hweyl_eq] at hdiff
  simp_rw [iterFwdDiff_add_linear_twist (show 2 ≤ j by omega) _ Φ ξ] at hdiff
  set Box : Finset (Fin j → ℤ) := Fintype.piFinset fun _ : Fin j ↦ Finset.Ioo (-(P : ℤ)) P
  have hinner_cap : ∀ h ∈ Box,
      ‖∑ m ∈ shiftedInter (Finset.Icc 1 (P : ℤ)) h, stdExp (iterFwdDiff h Φ m)‖ ≤
        Real.expSumCap (P : ℝ) (((k.factorial * ∏ r : Fin j, (h r).natAbs : ℕ) : ℝ) * α) := by
    intro h _; obtain ⟨c_h, hc_h⟩ := iterFwdDiff_pow_succ j h
    have hlin : ∀ m : ℤ, iterFwdDiff h Φ m =
        (m : ℝ) * (((k.factorial : ℤ) * ∏ r : Fin j, h r : ℤ) * α) + α * c_h := fun m ↦ by
      have h1 := congrFun (iterFwdDiff_const_mul h α (fun n : ℤ ↦ (n : ℝ) ^ (j + 1))) m
      rw [show Φ = fun n : ℤ ↦ α * (n : ℝ) ^ (j + 1) by simp [Φ, hjk], h1, hc_h m, hjk]
      push_cast; ring
    simp_rw [hlin]; refine (norm_sum_shiftedInter_Icc_le P h _ (α * c_h)).trans (le_of_eq ?_)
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
    have hcap := weyl_cap_sum_le (by omega : 2 ≤ k) hP hq hqPk hε hcop hα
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
  have hdiff' : ‖twistedPowerSum k P α ξ‖ ^ K₀ ≤ ((2 * (P : ℝ)) ^ (K₀ - k)) *
      (∑ h ∈ Box, ∑ m ∈ shiftedInter (Finset.Icc 1 (P : ℤ)) h,
        stdExp (iterFwdDiff h Φ m)).re := by rw [← hexp_sub]; exact hdiff
  refine (hdiff'.trans (mul_le_mul_of_nonneg_left hre_le_box (by positivity))).trans ?_
  rw [show ((2 * (P : ℝ)) ^ (K₀ - k)) * (C_sum * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε) * W) =
      ((2 : ℝ) ^ (K₀ - k) * C_sum) * ((P : ℝ) ^ (K₀ - k) * (P : ℝ) ^ ((k : ℝ) + (K₀ : ℝ) * ε)) * W
    by rw [mul_pow]; ring, hP_exp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hW_pos.le

theorem exists_twistedPowerSum_weyl_bound {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (P q : ℕ) (a : ℤ) (α ξ : ℝ),
      1 ≤ P → 1 ≤ q → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      ‖twistedPowerSum k P α ξ‖ ≤ C * (P : ℝ) ^ (1 + ε) *
        ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) ^ ((2 : ℝ) ^ (1 - (k : ℝ))) := by
  obtain ⟨C₁, hC₁_ge, hpow_weyl⟩ := twisted_pow_bound_of_q_le hk hε; set j : ℕ := k - 1
  set K₀ : ℕ := 2 ^ j; set θ : ℝ := (2 : ℝ) ^ (1 - (k : ℝ))
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ_le_one : θ ≤ 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_zero 2)
  have hθ_eq_inv : θ = (K₀ : ℝ)⁻¹ := by
    dsimp [θ, K₀, j]
    rw [show 1 - (k : ℝ) = -((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]
    push_cast; rfl
  set C : ℝ := C₁ ^ θ; have hC_ge_one : 1 ≤ C := Real.one_le_rpow hC₁_ge hθ_pos.le
  have hpart1 : ∀ (P q : ℕ) (a : ℤ) (α ξ : ℝ),
      1 ≤ P → 1 ≤ q → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        ‖twistedPowerSum k P α ξ‖ ≤ C * (P : ℝ) ^ (1 + ε) *
          ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) ^ θ := by
    intro P q a α ξ hP hq hcop hα
    have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
    have hP1 : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    set W : ℝ := (q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k
    rcases le_or_gt q (P ^ k) with hqPk | hqPk
    · have hpow := hpow_weyl P q a α ξ hP hq hqPk hcop hα
      have hK₀_pos : (0 : ℝ) < K₀ := by positivity
      have hlhs : (‖twistedPowerSum k P α ξ‖ ^ K₀) ^ θ = ‖twistedPowerSum k P α ξ‖ := by
        rw [hθ_eq_inv, ← Real.rpow_natCast _ K₀, ← Real.rpow_mul (norm_nonneg _),
          mul_inv_cancel₀ hK₀_pos.ne', Real.rpow_one]
      have hrhs : (C₁ * (P : ℝ) ^ ((K₀ : ℝ) * (1 + ε)) * W) ^ θ =
          C * (P : ℝ) ^ (1 + ε) * W ^ θ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        congr 2
        rw [hθ_eq_inv, ← Real.rpow_mul hP_pos.le,
          show (K₀ : ℝ) * (1 + ε) * (K₀ : ℝ)⁻¹ = 1 + ε by field_simp [hK₀_pos.ne']]
      rw [← hlhs, ← hrhs]; exact Real.rpow_le_rpow (by positivity) hpow hθ_pos.le
    · have hW_ge_one : 1 ≤ W := by
        have hdiv : 1 ≤ (q : ℝ) / (P : ℝ) ^ k :=
          (one_le_div (by positivity)).mpr (by exact_mod_cast hqPk.le)
        dsimp [W]; linarith [inv_nonneg.mpr hq_pos.le, inv_nonneg.mpr hP_pos.le]
      have hP_rpow : (P : ℝ) ≤ (P : ℝ) ^ (1 + ε) := by
        conv_lhs => rw [← Real.rpow_one (P : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      exact (by simpa using norm_twistedPowerSum_le k P α ξ : ‖twistedPowerSum k P α ξ‖ ≤ 1 * (P : ℝ) * 1).trans
        (mul_le_mul (mul_le_mul hC_ge_one hP_rpow hP_pos.le (by positivity))
          (Real.one_le_rpow hW_ge_one hθ_pos.le) zero_le_one (by positivity))
  exact ⟨C, zero_lt_one.trans_le hC_ge_one, hpart1⟩

/-- Equation (32) of arXiv:2611.05267v2 for integer lengths Y. -/
theorem cubicWeyl_with_linear_twist {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (Y q : ℕ) (a : ℤ) (θ ξ : ℝ),
      1 ≤ Y → 1 ≤ q → IsCoprime a (q : ℤ) → |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2 →
      ‖∑ n ∈ Finset.Icc 1 Y, stdExp (θ * (n : ℝ)^3 + ξ * n)‖ ≤
        C * (Y : ℝ)^(1 + ε) *
        ((q : ℝ)⁻¹ + (Y : ℝ)⁻¹ + (q : ℝ) / (Y : ℝ)^3) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_twistedPowerSum_weyl_bound (k := 3) (by decide) hε
  refine ⟨C, hC, ?_⟩
  intro Y q a θ ξ hY hq ha hθ
  convert h Y q a θ ξ hY hq ha hθ using 1 <;> norm_num [twistedPowerSum]


/-- The factors in the cubic Weyl bound combine into an increasing function of the length. -/
theorem cubicWeyl_scale_mono {ε p y q : ℝ} (hε : 0 ≤ ε) (hp : 0 < p) (hpy : p ≤ y)
    (hq : 0 < q) :
    p^(1+ε) * (q⁻¹ + p⁻¹ + q/p^3)^(1/4 : ℝ) ≤
    y^(1+ε) * (q⁻¹ + y⁻¹ + q/y^3)^(1/4 : ℝ) := by
  have factor (x : ℝ) (hx : 0 < x) :
      x^(1+ε) * (q⁻¹ + x⁻¹ + q/x^3)^(1/4 : ℝ) =
      x^ε * (x^4/q + x^3 + q*x)^(1/4 : ℝ) := by
    have hid : x^4/q + x^3 + q*x = x^4 * (q⁻¹ + x⁻¹ + q/x^3) := by
      field_simp [hx.ne', hq.ne'] <;> ring
    have hroot : (x ^ (4 : ℕ)) ^ (1/4 : ℝ) = x := by
      rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx.le]
      norm_num
    rw [hid, Real.mul_rpow (by positivity) (by positivity), hroot, Real.rpow_add hx, Real.rpow_one]
    ring
  rw [factor p hp, factor y (hp.trans_le hpy)]
  gcongr
  exact Real.rpow_nonneg (hp.trans_le hpy).le _


/-- Equation (32) with the real endpoint and the uniform real linear twist of the paper. -/
theorem cubicWeyl_real_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (Y : ℝ) (q : ℕ) (a : ℤ) (θ ξ : ℝ),
      1 ≤ Y → 1 ≤ q → IsCoprime a (q : ℤ) → |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2 →
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, stdExp (θ * (n : ℝ)^3 + ξ * n)‖ ≤
        C * Y^(1 + ε) *
        ((q : ℝ)⁻¹ + Y⁻¹ + (q : ℝ) / Y^3) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := cubicWeyl_with_linear_twist hε
  refine ⟨C, hC, ?_⟩
  intro Y q a θ ξ hY hq ha hθ
  have hp : 1 ≤ ⌊Y⌋₊ := (Nat.one_le_floor_iff Y).mpr hY
  have hmono := cubicWeyl_scale_mono (q := (q : ℝ)) hε.le
    (Nat.cast_pos.mpr hp) (Nat.floor_le (by linarith : 0 ≤ Y)) (Nat.cast_pos.mpr hq)
  refine (h ⌊Y⌋₊ q a θ ξ hp hq ha hθ).trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmono hC.le

end CircleMethod
