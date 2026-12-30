import Progressions.PSZMix
open Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Progressions.PSZ
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {C : ℝ}

/-- Relative mixing only compares each lag to a bounded sequence. The
comparison sequence need not converge. -/
theorem van_der_corput_comparison {u : ℕ → F} {a : ℕ → ℝ} (h : ∀ n, ‖u n‖ ≤ C)
    (hlim : ∀ᶠ k in atTop, ∃ v : ℕ → ℝ,
      (∀ N > 0, |v N| ≤ |a k|) ∧ Tendsto (fun N => lag u N k - v N) atTop (𝓝 0))
    (ha : Tendsto (fun H => av H (fun k => |a k|)) atTop (𝓝 0)) :
    Tendsto (fun N => av N u) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp hlim
  apply van_der_corput h
  intro ε hε
  have hc := (norm_nonneg _).trans (h 0)
  have he : 0 < ε/3 := by positivity
  obtain ⟨H,⟨⟨hH,hH'⟩,hv⟩,hd⟩ :=
    ((((eventually_gt_atTop 0).and (eventually_ge_atTop K)).and
      (ha.eventually_lt_const he)).and
      ((tendsto_const_div_atTop_nhds_zero_nat (K*C^2)).eventually_lt_const he)).exists
  let b := fun k : ℕ => if k < K then C^2 else (0:ℝ)
  have hb : av H b = K*C^2/H := by
    rw [av_real]
    have eq : (∑ i ∈ range H, b i) = K*C^2 := by
      conv_lhs => rw [← Nat.add_sub_of_le hH',sum_range_add]
      rw [show (∑ i ∈ range K, b i) = ∑ _i ∈ range K, C^2 from
        sum_congr rfl (fun i hi => if_pos (mem_range.mp hi))]
      simp [b,nsmul_eq_mul]
    rw [eq]
  have hu : ∀ᶠ N in atTop, ∀ k ∈ range H, |lag u N k| ≤ |a k| + b k + ε/3 := by
    rw [eventually_all_finset]
    intro k _
    by_cases hk : k < K
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hlag : |lag u N k| ≤ C^2 := by
        rw [lag,← Real.norm_eq_abs]
        apply av_norm_le hN
        intro n
        rw [Real.norm_eq_abs,pow_two]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (h _) (h _) (norm_nonneg _) hc)
      simp only [b,if_pos hk]
      linarith [abs_nonneg (a k)]
    · obtain ⟨v,hv,ht⟩ := hK k (not_lt.mp hk)
      filter_upwards [eventually_gt_atTop 0,ht.abs.eventually_lt_const
        (show |(0:ℝ)| < ε/3 by rwa [abs_zero])] with N hN hn
      simp only [b,if_neg hk,add_zero]
      linarith [abs_sub_abs_le_abs_sub (lag u N k) (v N), hv N hN]
  refine ⟨H,hH,?_⟩
  filter_upwards [hu] with N hN
  refine (av_mono hN).trans_lt ?_
  rw [av_add,av_add,av_const hH,hb]
  linarith

end Progressions.PSZ

