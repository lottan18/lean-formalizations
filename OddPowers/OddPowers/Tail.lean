import OddPowers.Progression
/-! Removing the truncation in the Laplace integral and comparing
the integral to the sum on a single residue class. -/

noncomputable section
open Filter MeasureTheory Real Finset
namespace OddPowers

variable {z : ℂ} {k M L : ℕ} {q δ : ℝ}

def Tail (k M : ℕ) (ρ : ℝ) : Prop :=
  ∀ t : ℝ, M ≤ t → Real.exp (-ρ*t^k) ≤ t^(-2:ℝ)

lemma tail_eventually (hk : 0 < k) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∀ᶠ M : ℕ in atTop, Tail k M ((M:ℝ)^(δ-k)) := by
  have hd'' : δ ≤ (k:ℝ) := hd'.trans (by exact_mod_cast hk)
  have ht := (tendsto_rpow_atTop hd).eventually
    ((isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-2/δ)).bound zero_lt_one)
  obtain ⟨u,hu⟩ := eventually_atTop.1 ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u),
    eventually_gt_atTop 0] with M hM hM'
  intro t ht
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast hM'
  have ht0 := hM0.trans_le ht
  have he := hu t (hM.trans ht)
  rw [one_mul,neg_one_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    ← Real.rpow_mul ht0.le,mul_div_cancel₀ _ hd.ne',Real.norm_eq_abs,
    abs_of_pos (by positivity)] at he
  apply le_trans _ he
  rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff]
  have hs := Real.rpow_le_rpow_of_nonpos hM0 ht (sub_nonpos.mpr hd'')
  have heq : t^(δ-k) * t^k = t^δ := by
    rw [← Real.rpow_natCast,← Real.rpow_add ht0,sub_add_cancel]
  exact heq.ge.trans (mul_le_mul_of_nonneg_right hs (by positivity))

lemma model_tail (hk : 0 < k) (hz : 0 < z.re) (hM : 1 ≤ M) (h : Tail k M z.re)
    {T : ℝ} (hT : (M:ℝ) ≤ T) :
    ‖model k z - ∫ x in (0:ℝ)..T, kernel k z x‖ ≤ 1 := by
  have hT1 : 1 ≤ T := le_trans (by exact_mod_cast hM) hT
  have hT0 := zero_lt_one.trans_le hT1
  have hi := kernel_integrable hk hz
  rw [model,intervalIntegral.integral_of_le hT0.le,← Set.Ioc_union_Ioi_eq_Ioi hT0.le,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set (fun x hx => hx.1)) (hi.mono_set (Set.Ioi_subset_Ioi hT0.le)),
    add_sub_cancel_left]
  apply le_trans (norm_integral_le_of_norm_le
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hT0) ?_)
  · rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hT0]
    norm_num
    rw [Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ hT1
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [kernel_norm]
  exact h t (hT.trans (le_of_lt ht))

lemma track_integral (k : ℕ) (z : ℂ) (q : ℝ) (L : ℕ) :
    (∫ t in (0:ℝ)..q, track k z q L t) = ∫ x in (0:ℝ)..(q*L), kernel k z x := by
  induction L with
  | zero => simp [track]
  | succ n ih =>
    have he (t : ℝ) : track k z q (n+1) t = track k z q n t + kernel k z (q*n+t) :=
      sum_range_succ _ n
    have hf : Continuous (track k z q n) := by unfold track; fun_prop
    simp_rw [he]
    rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => kernel k z (q*n+t)) by fun_prop).intervalIntegrable _ _),
      ih,intervalIntegral.integral_comp_add_left,add_zero,
      intervalIntegral.integral_add_adjacent_intervals
        ((kernel_cont _ _).intervalIntegrable _ _) ((kernel_cont _ _).intervalIntegrable _ _),
      Nat.cast_succ,mul_add,mul_one]

lemma track_mean (hk : 0 < k) (hz : 0 < z.re) (hq : 1 ≤ q)
    (hM : 1 ≤ M) (hT : (M:ℝ) ≤ q*L) (ht : Tail k M z.re)
    (h : ‖z‖ * step k q (q*L+q) ≤ 1/8) :
    ‖track k z q L q - model k z / (q:ℂ)‖ ≤ 11 := by
  have hq0 := zero_lt_one.trans_le hq
  have hf : Continuous (track k z q L) := by unfold track; fun_prop
  have hb : ∀ t ∈ Set.uIoc (0:ℝ) q, ‖track k z q L q - track k z q L t‖ ≤ 10 := by
    intro t ht
    rw [Set.uIoc_of_le hq0.le] at ht
    apply (track_diff hz hq0 h ⟨ht.1.le,ht.2⟩ ⟨hq0.le,le_rfl⟩).trans
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ ht.1.le) (by positivity)).trans
      (div_mul_cancel₀ _ hq0.ne').le
  have hj := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,Complex.real_smul,track_integral,
    abs_of_pos hq0] at hj
  have hu := model_tail hk hz hM ht hT
  rw [norm_sub_rev] at hu
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  rw [← mul_div_cancel_left₀ (track k z q L q) hq',← sub_div,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0,div_le_iff₀ hq0]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hj hu).trans (by linarith))

end OddPowers
