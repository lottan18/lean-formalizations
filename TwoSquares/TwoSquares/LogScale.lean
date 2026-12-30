import TwoSquares.Retention
import TwoSquares.Scale

/-! The logarithmic scale in (8), with an arbitrary power saving in the tail. -/
noncomputable section
namespace TwoSquares.Paper
open Real Filter

def H (N : ℕ) := ((N:ℝ) / (log N)^100) ^ (1/4:ℝ)

theorem H_four {N : ℕ} (h : 1 < N) : (H N)^4 = N / (log N)^100 := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast h
  have hl := log_pos hn
  rw [H, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem log_large (b : ℝ) : ∀ᶠ N : ℕ in atTop, b ≤ log N :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop b)

theorem gaussian_tail (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, tailFactor (H N) N ≤ (N:ℝ)^(-A) := by
  filter_upwards [log_large (max 1 (16*A)), eventually_gt_atTop 1] with N hl hn
  have h1 := (le_max_left _ _).trans hl
  have hA := (le_max_right _ _).trans hl
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hlog : 0 < log N := by linarith
  rw [tailFactor, H_four hn, Real.rpow_def_of_pos hp, Real.exp_le_exp]
  have ht : 16*A*log N ≤ log N ^ 100 :=
    (mul_le_mul_of_nonneg_right hA hlog.le).trans
      (by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num))
  rw [show (N:ℝ)/(16*((N:ℝ)/log N ^ 100)) = log N^100 / 16 by field_simp]
  linarith

theorem scale_bounds {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1/4-δ) ≤ H N ∧ (H N)^2 ≤ N ∧ 0 < H N := by
  have he := (isLittleO_log_rpow_rpow_atTop (100:ℝ) (show 0 < 4*δ by positivity)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, log_large 1,
    eventually_gt_atTop 1] with N he hl hn
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn.le
  have hp : (0:ℝ) < N := by linarith
  have hlog : 0 < log N := by linarith
  have hc : log N ^ 100 ≤ (N:ℝ)^(4*δ) := by
    simpa [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog 100),
      abs_of_pos (Real.rpow_pos_of_pos hp (4*δ)), abs_of_pos hlog] using he
  refine ⟨?_,?_,by unfold H; positivity⟩
  · calc
      _ = ((N:ℝ) / (N:ℝ)^(4*δ))^(1/4:ℝ) := by
        rw [show (N:ℝ) / (N:ℝ)^(4*δ) = (N:ℝ)^(1-4*δ) by rw [Real.rpow_sub hp, Real.rpow_one],
          ← Real.rpow_mul hp.le]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hp.le (by positivity) hc) (by norm_num)
  · have hb := H_four hn
    have hu := div_le_self hp.le (one_le_pow₀ (n:=100) hl)
    nlinarith [show (0:ℝ) ≤ H N ^ 2 by positivity]

theorem H_tendsto : Tendsto H atTop atTop :=
  tendsto_atTop_mono' atTop ((scale_bounds (by norm_num : (0:ℝ)<1/8)).mono
      (fun _ h => h.1))
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4-1/8)).comp tendsto_natCast_atTop_atTop)

theorem truncation_bounds :
    ∀ᶠ N : ℕ in atTop, loss (H N) N ≤ 7 ∧ loss (H N) N < Z (H N) := by
  have ht := ((tendsto_const_nhds (x:=κ)).pos_mul_atTop κ_pos H_tendsto).eventually
    (eventually_gt_atTop 7)
  filter_upwards [scale_bounds (by norm_num : (0:ℝ)<1/8), ht, gaussian_tail 1,
    eventually_ge_atTop 1] with N hb ht he hn
  rw [Real.rpow_neg_one] at he
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have hL : loss (H N) N ≤ 7 := by
    unfold loss
    calc
      _ ≤ 1 + 2 * (N : ℝ)⁻¹ * (1 + 2 * (N : ℝ)) := by
        have ht0 : 0 < tailFactor (H N) N := Real.exp_pos _
        have := hb.2.1
        gcongr
      _ ≤ 7 := by field_simp; linarith
  exact ⟨hL,hL.trans_lt (ht.trans_le (Z_lower hb.2.2))⟩

theorem large_witness (h : SmoothBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      ∃ c, Witness N (B * (N : ℝ) ^ (-(1/8 : ℝ) + ε)) c := by
  let δ : ℝ := min ε (1/16)
  have hd : 0 < δ := lt_min hε (by norm_num)
  have hdε : δ ≤ ε := min_le_left _ _
  have hd1 : δ ≤ 1/16 := min_le_right _ _
  obtain ⟨C,hC,hmain⟩ := h δ hd
  have hk := κ_pos
  refine ⟨C + 14 / κ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, truncation_bounds, scale_bounds hd,
    H_tendsto.eventually hmain] with N hn ht hb hw
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  obtain ⟨D,hD⟩ := hw
  refine ⟨_, (D.retained_witness hb.2.2 N ht.2 hD).mono ?_⟩
  rw [add_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hC.le
    calc
      _ ≤ ((N:ℝ)^(1/4-δ))^(-(1/2:ℝ)+δ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hb.1 (by linarith)
      _ ≤ _ := by
        rw [← Real.rpow_mul hp.le]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by nlinarith [sq_nonneg δ])
  · calc
      _ ≤ 14 / (κ * (N:ℝ)^(1/4-δ)) :=
        div_le_div₀ (by norm_num) (by linarith [ht.1]) (by positivity)
          ((mul_le_mul_of_nonneg_left hb.1 hk.le).trans (Z_lower hb.2.2))
      _ = 14 / κ * (N:ℝ)^(-(1/4-δ)) := by rw [Real.rpow_neg hp.le]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (by positivity)

theorem powerSaving_of_smoothBound (h : SmoothBound) : PowerSaving := by
  intro ε hε
  obtain ⟨B, hb, hw⟩ := large_witness h hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp hw
  let C : ℝ := max B M
  have hc : 0 < C := lt_of_lt_of_le hb (le_max_left _ _)
  refine ⟨C, hc, ?_⟩
  intro N hn
  by_cases hm : M ≤ N
  · obtain ⟨c, hW⟩ := hM N hm
    exact ⟨c, hW.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · refine ⟨_, (trivial_witness hn).mono ?_⟩
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
    have hp : (0 : ℝ) < N := by linarith
    have he : (N : ℝ) ≤ C :=
      le_trans (by exact_mod_cast (lt_of_not_ge hm).le : (N : ℝ) ≤ M) (le_max_right _ _)
    calc
      (1 : ℝ) = N * (N : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hp.ne']
      _ ≤ _ := mul_le_mul he (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (by positivity) hc.le

end TwoSquares.Paper
