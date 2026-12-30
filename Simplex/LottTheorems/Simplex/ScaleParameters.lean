import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The parameter estimates in the last part of Section 9
Lott–Magyar–Ponagandla, arXiv:2609.13126v4, equations (9.6)–(9.8).
-/
namespace LottTheorems.Simplex
open Filter Topology

/-- At the selected scale, taking the integer part loses at most a factor of two. -/
theorem scale_floor_bounds {y : ℝ} (hy : 2 ≤ y) :
    y/2 ≤ (⌊y⌋₊ : ℝ) ∧ (⌊y⌋₊ : ℝ) ≤ y := by
  exact ⟨by linarith [Nat.lt_floor_add_one y], Nat.floor_le (by linarith)⟩

/-- For each *fixed* cutoff A and exponent factor s the loss (A/c)^(sc) tends to one.
In (9.7), A=2H^(L+3); fixing H before decreasing c is essential. -/
theorem fixed_cutoff_rpow_tendsto_one {A : ℝ} (hA : 0 < A) (s : ℝ) :
    Tendsto (fun c : ℝ ↦ (A/c)^(s*c)) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun c : ℝ ↦ s*(c*Real.log A - c*Real.log c)) :=
    continuous_const.mul ((continuous_id.mul continuous_const).sub Real.continuous_mul_log)
  have hlim : Tendsto (fun c : ℝ ↦ Real.exp (s*(c*Real.log A-c*Real.log c)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using ((Real.continuous_exp.comp hcont).tendsto 0).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc' : 0 < c := hc
  rw [Real.rpow_def_of_pos (div_pos hA hc'), Real.log_div hA.ne' hc'.ne']
  congr 1
  ring

/-- The full low-t major-arc multiplier in (9.7) tends to zero. -/
theorem fixed_cutoff_multiplier_tendsto_zero {A : ℝ} (hA : 0 < A) (s : ℝ) :
    Tendsto (fun c : ℝ ↦ (A/c)^(s*c) * Real.sqrt ((A/c)^c-1+c)) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun c : ℝ ↦ (A/c)^c) (𝓝[>] 0) (𝓝 1) := by
    simpa using fixed_cutoff_rpow_tendsto_one hA 1
  have hc : Tendsto (fun c : ℝ ↦ c) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hrad := (hpow.sub (tendsto_const_nhds (x := (1:ℝ)))).add hc
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hrad
  simpa using (fixed_cutoff_rpow_tendsto_one hA s).mul hsqrt

/-- The weight t^(γ/2) on t>H is dominated by the summable t^γ weight of Lemma 8.6. -/
theorem cutoff_tail_weight {H t γ : ℝ} (hH : 0 < H) (ht : H ≤ t) (hγ : 0 ≤ γ) :
    t^(γ/2) ≤ H^(-(γ/2)) * t^γ := by
  have ht' := hH.trans_le ht
  have hHpow := Real.rpow_pos_of_pos hH (γ/2)
  rw [Real.rpow_neg hH.le, ← div_eq_inv_mul, le_div_iff₀ hHpow]
  calc
    _ ≤ t^(γ/2) * t^(γ/2) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hH.le ht (by linarith)) (Real.rpow_nonneg ht'.le _)
    _ = _ := by rw [← Real.rpow_add ht']; congr 1; ring

/-- Dividing the minor-arc bound by αᴷ and using α≥N⁻ᶜ gives the power of N in §9. -/
theorem minor_arc_density_absorption {N α κ γ L K c : ℝ} (hN : 0 < N)
    (hα : N^(-c) ≤ α) (hK : 0 ≤ K) :
    (N^κ)^(-(γ/L)) * α^(-(K/2)) ≤ N^(-κ*γ/L + c*K/2) := by
  calc
    _ ≤ (N^κ)^(-(γ/L)) * (N^(-c))^(-(K/2)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN _) hα (by linarith))
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hN _) _).le
    _ = _ := by rw [← Real.rpow_mul hN.le, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]; congr 1; ring

/-- A uniform large-N cutoff exists as soon as cK/2 < κγ/L. -/
theorem minor_arc_eventually_small {κ γ L K c b : ℝ} (C : ℝ) (hb : 0 < b)
    (hc : c*K/2 < κ*γ/L) :
    ∀ᶠ N : ℝ in atTop, C*N^(-κ*γ/L+c*K/2) < b := by
  have he : -κ*γ/L+c*K/2 = -(κ*γ/L-c*K/2) := by ring
  rw [he]
  have ht : Tendsto (fun N : ℝ ↦ C*N^(-(κ*γ/L-c*K/2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hc)).const_mul C
  exact (tendsto_order.mp ht).2 b hb

/-- The positive exponent c can meet both a vanishing major-arc error and every fixed
strict upper bound. In Section 9 the latter includes 1/2 and 2κγ/(KL). -/
theorem exists_small_scale_exponent {ε : ℝ → ℝ} (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    {b cmax : ℝ} (hb : 0 < b) (hmax : 0 < cmax) : ∃ c, 0 < c ∧ c < cmax ∧ ε c < b := by
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧ c < cmax ∧ ε c < b := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hid).2 cmax hmax,
      (tendsto_order.mp hε).2 b hb] with c hc hmax' he'
    exact ⟨hc, hmax', he'⟩
  exact he.exists

end LottTheorems.Simplex
