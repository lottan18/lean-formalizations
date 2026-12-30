import TwoSquares.Sampling

/-! # Quantitative lower bound for the sampled profile -/
noncomputable section
namespace TwoSquares.Profile
open Filter Finset

variable (u : Profile)

theorem lower_sample_interval :
    ∃ t γ c : ℝ, 1 ≤ t ∧ 0 < γ ∧ 0 < c ∧
        ∀ x ∈ Set.Icc t (t+γ), c ≤ u.U x := by
  obtain ⟨t, ht⟩ := u.positive
  obtain ⟨d, hd, he⟩ := Metric.continuousAt_iff.mp (u.cont.continuousAt (x := t))
    (u.U t / 2) (by positivity)
  refine ⟨t, d/2, u.U t / 2, (u.support t ht.ne').1, by positivity, by positivity, ?_⟩
  rintro x ⟨hx, hy⟩
  have h := he (x := x) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at h
  linarith

theorem total_lower :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ H : ℝ in atTop, b * H ≤ u.total H := by
  obtain ⟨t, γ, c, ht, hg, hc, hu⟩ := u.lower_sample_interval
  refine ⟨c * γ / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 / γ)] with H hH hk
  have hp : 0 < H := by linarith
  let a := ⌈t*H⌉₊
  let b := ⌊(t+γ)*H⌋₊
  let s := Icc a b
  have hc' (x : ℕ) (hx : x ∈ s) : c ≤ u.sample H x := by
    obtain ⟨hl, hr⟩ := mem_Icc.mp hx
    apply hu
    exact ⟨(le_div_iff₀ hp).mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr hl)),
      (div_le_iff₀ hp).mpr ((Nat.cast_le.mpr hr).trans (Nat.floor_le (by positivity)))⟩
  have hsub : s ⊆ grid H := by
    intro x hx
    have hm := u.support _ (lt_of_lt_of_le hc (hc' x hx)).ne'
    rw [grid, mem_Icc, Nat.le_floor_iff (by positivity)]
    have hh := (le_div_iff₀ hp).mp hm.1
    have hl : (1 : ℝ) ≤ x := by linarith
    exact ⟨by exact_mod_cast hl, (div_le_iff₀ hp).mp hm.2⟩
  have hcount : γ*H / 2 ≤ (s.card : ℝ) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ t*H)
    have h2 := Nat.lt_floor_add_one ((t+γ)*H)
    have hs : (b : ℝ)+1 ≤ (s.card : ℝ) + a := by
      rw [show s.card = b+1-a by exact Nat.card_Icc _ _]
      exact_mod_cast (show b+1 ≤ b+1-a+a by omega)
    change (a : ℝ) < _ at h1
    change _ < (b : ℝ) + 1 at h2
    linarith [(div_le_iff₀ hg).mp hk]
  calc
    _ = γ*H/2*c := by ring
    _ ≤ s.card*c := mul_le_mul_of_nonneg_right hcount hc.le
    _ = ∑ _ ∈ s, c := by simp
    _ ≤ _ := sum_le_sum hc'
    _ ≤ u.total H := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ u.nonneg _)

def prob (H : ℝ) (x : ℕ) := u.sample H x / u.total H

theorem prob_mass {H : ℝ} (h : 0 < u.total H) :
    ∑ x ∈ grid H, u.prob H x = 1 := by
  simp only [prob, ← sum_div]
  exact div_self h.ne'

theorem prob_eventually {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ H : ℝ in atTop, ∀ x ∈ grid H, 0 ≤ u.prob H x ∧ u.prob H x ≤ H^τ / H := by
  obtain ⟨b, hb, he⟩ := u.total_lower
  obtain ⟨M, hm⟩ := u.cont.bddAbove_range_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun x hx ↦ u.support x hx))
  filter_upwards [he, eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop ht).eventually_ge_atTop (M/b)] with H h h0 hk
  have hp : 0 < u.total H := (mul_pos hb h0).trans_le h
  intro x _
  have hn : 0 ≤ u.sample H x := u.nonneg _
  have hx : u.sample H x ≤ M := hm ⟨_, rfl⟩
  refine ⟨div_nonneg hn hp.le, ?_⟩
  calc
    u.prob H x ≤ M / (b*H) := div_le_div₀ (hn.trans hx) hx (by positivity) h
    _ ≤ _ := by rw [← div_div]; exact div_le_div_of_nonneg_right hk h0.le

end TwoSquares.Profile
