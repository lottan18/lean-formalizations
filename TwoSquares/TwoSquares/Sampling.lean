import TwoSquares.Scale
import TwoSquares.Integral

/-! # Sampling the fixed profile U as in Theorem 3.2 -/
noncomputable section
namespace TwoSquares.Profile
open Finset Filter

variable (u : Profile)

def grid (H : ℝ) := Icc 1 ⌊2*H⌋₊

def sample (H : ℝ) (x : ℕ) : ℝ := u.U ((x : ℝ) / H)

def total (H : ℝ) : ℝ := ∑ x ∈ grid H, u.sample H x

theorem total_eventually_pos : ∀ᶠ H : ℝ in atTop, 0 < u.total H := by
  obtain ⟨t, ht⟩ := u.positive
  obtain ⟨hlo, hhi⟩ := u.support t ht.ne'
  have hfloor := tendsto_nat_floor_mul_div_atTop (by linarith : 0 ≤ t)
  have hU := (u.cont.tendsto t).comp hfloor
  filter_upwards [eventually_ge_atTop (1 : ℝ), hU.eventually (lt_mem_nhds ht)] with H hH he
  have h : 0 < H := by linarith
  have hin : ⌊t*H⌋₊ ∈ grid H := by
    rw [grid, mem_Icc]
    exact ⟨Nat.floor_pos.mpr (by nlinarith), Nat.floor_mono (by gcongr)⟩
  exact lt_of_lt_of_le he (single_le_sum (f := u.sample H) (fun _ _ ↦ u.nonneg _) hin)

/-- The spatial probabilities in the paper factor as a product. -/
def window (H : ℝ) (hH : 0 < H) (h : 0 < u.total H) : Window H where
  points := grid H ×ˢ grid H
  w p := u.sample H p.1 * u.sample H p.2 / u.total H ^ 2
  nonneg _ _ := div_nonneg (mul_nonneg (u.nonneg _) (u.nonneg _)) (sq_nonneg _)
  mass := by
    rw [← sum_div, sum_product]
    change (∑ x ∈ grid H, ∑ y ∈ grid H, u.sample H x * u.sample H y) / u.total H^2 = 1
    rw [← sum_mul_sum]
    exact (show u.total H * u.total H / u.total H^2 = 1 by rw [← sq, div_self (by positivity)])
  lower p hp := by
    have h1 := (mem_Icc.mp (mem_product.mp hp).1).1
    have hx : 0 < p.1 := h1
    unfold normForm
    positivity
  upper p hp := by
    have bound {x : ℕ} (hx : x ∈ grid H) : (x : ℝ)^2 ≤ (2*H)^2 := by
      have hx' : (x : ℝ) ≤ 2*H :=
        le_trans (by exact_mod_cast (mem_Icc.mp hx).2) (Nat.floor_le (by positivity))
      gcongr
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    unfold normForm
    push_cast
    linarith [bound hx, bound hy]

/-- Re B_H, combining ±v and restricting spatial indices to the support. -/
def B (H θ : ℝ) : ℝ :=
  ∑ p ∈ grid H ×ˢ grid H, u.sample H p.1 * u.sample H p.2 * series H p θ

def F (H θ : ℝ) : ℝ := u.B H θ / u.B H 0

theorem B_zero (H : ℝ) : u.B H 0 = u.total H ^ 2 * Z H := by
  have hs (p : ℕ × ℕ) : series H p 0 = Z H := by simp [series, Z]
  simp only [B, hs, ← sum_mul, sum_product, total, sq, sum_mul_sum]

theorem B_eventually_pos : ∀ᶠ H : ℝ in atTop, 0 < u.B H 0 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), u.total_eventually_pos] with H hH h
  rw [B_zero]
  exact mul_pos (sq_pos_of_pos h) (Z_pos hH)

theorem F_eq_transform {H : ℝ} (hH : 0 < H) (h : 0 < u.total H) (θ : ℝ) :
    u.F H θ = (u.window H hH h).transform θ := by
  rw [F, B_zero, ← div_div]
  simp only [B, Window.transform, window, div_mul_eq_mul_div, ← sum_div]

/-- The real estimate from Theorem 3.2, for a fixed profile. -/
def FourierBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop,
    ∀ θ : ℝ, -(C * H ^ (-(1/2 : ℝ) + δ)) ≤ u.F H θ

theorem smoothBound_of_fourierBound (h : u.FourierBound) : SmoothBound := by
  intro δ hδ
  obtain ⟨C, hc, he⟩ := h δ hδ
  refine ⟨C, hc, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), u.total_eventually_pos, he] with H hH hp hh
  exact ⟨u.window H hH hp, fun θ ↦ (hh θ).trans_eq (u.F_eq_transform hH hp θ)⟩

theorem powerSaving_of_fourierBound (h : u.FourierBound) : PowerSaving :=
  powerSaving_of_smoothBound (u.smoothBound_of_fourierBound h)

end TwoSquares.Profile
