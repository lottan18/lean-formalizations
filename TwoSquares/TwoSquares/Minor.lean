import TwoSquares.MinorTail
import TwoSquares.MinorAlgebra

/-! # Minor-arc estimate for arbitrary admissible profiles -/
noncomputable section
namespace TwoSquares
open Filter Real Finset

namespace Minor
open Profile

theorem truncation_bound (u : Profile) {σ τ : ℝ} (hs : 0 < σ) (hs' : σ < 1/4)
    (ht : 0 < τ) (ht' : τ ≤ 1) :
    ∀ᶠ H : ℝ in atTop, ∀ θ : ℝ, ∀ r : ℚ, Q H σ < r.den → (r.den : ℝ) ≤ H^4 / Q H σ →
    |θ - r| ≤ 1 / (r.den : ℝ)^2 →
    (truncated (grid H) (dilationGrid H (H^τ)) (u.prob H) (gauss H) θ)^2 ≤
      121 * H^2 * (H^τ)^6 / Q H σ := by
  filter_upwards [eventually_ge_atTop (2:ℝ), u.prob_eventually ht, u.total_eventually_pos,
    divisor_eventually ht, log_eventually ht] with H hH hw hmass hd hl
  intro θ r hq hq' hr
  have hh : 1 ≤ H := by linarith
  have hp : 0 < H := by linarith
  let E := H^τ
  let K := ⌊2*H⌋₊
  let V := ⌊H*E⌋₊
  have hE : 1 ≤ E := Real.one_le_rpow hh ht.le
  have hEH : E ≤ H := (Real.rpow_le_rpow_of_exponent_le hh ht').trans (Real.rpow_one _).le
  have hEp : 0 < E := by linarith
  have hQ : 1 ≤ Q H σ := Real.one_le_rpow hh (by linarith : 0 ≤ 1 - 4*σ)
  have hQH : Q H σ ≤ H := (Real.rpow_le_rpow_of_exponent_le hh
    (by linarith : 1-4*σ ≤ 1)).trans (Real.rpow_one _).le
  have hK : (K : ℝ) ≤ 2*H := Nat.floor_le (by positivity)
  have hV : (V : ℝ) ≤ H*E := Nat.floor_le (by positivity)
  have hK' : ∀ x ∈ grid H, x ≤ K := fun x hx ↦ (mem_Icc.mp hx).2
  have hV' : ∀ x ∈ dilationGrid H E, x ≤ V := fun x hx ↦ Nat.le_of_lt_succ (mem_range.mp hx)
  have hKc : ((grid H).card : ℝ) ≤ 2*H := by simpa [grid, Nat.card_Icc] using hK
  have hVc : ((dilationGrid H E).card : ℝ) ≤ 2*H*E := by
    rw [dilationGrid, card_range, Nat.cast_add, Nat.cast_one]
    change (V : ℝ) + 1 ≤ _
    nlinarith
  have hδ : 0 < τ/8 := by positivity
  apply (finite_bound hK' hV' hw (u.prob_mass hmass)
    (fun v _ ↦ ⟨(gauss_pos H v).le, gauss_le_one H v⟩) hr hδ).trans
  have hq1 := hQ.trans hq.le
  have hlog := hl _ hq1 (hq'.trans (div_le_self (by positivity) hQ))
  have hsp := spacing_scale hh hE hQ hQH (Nat.cast_nonneg _) hK (Nat.cast_nonneg _) hV
    hq.le hq' hlog
  have hl0 := Real.log_nonneg hq1
  exact total_scale hh hE hQ hQH (Nat.cast_nonneg _) hKc hVc
    (divisorLoss_nonneg _ hδ) (hd K (by nlinarith))
    (hd V (by nlinarith)) (by positivity) hsp (Nat.cast_nonneg _) hV

theorem finish {σ τ H X : ℝ} (hs : 0 < σ) (ht : 0 < τ) (hh : 1 ≤ H)
    (hx : X^2 ≤ 121 * H^2 * (H^τ)^6 / Q H σ) :
    (|X| + 3) / Z H ≤ (14 / κ) * H^(-(1/2 : ℝ) + 2*σ + 3*τ) := by
  have hp : 0 < H := by linarith
  let z := -(1/2 : ℝ) + 2*σ + 3*τ
  have he : 1 ≤ H * H^z := by
    have h := Real.one_le_rpow hh (by unfold z; linarith : 0 ≤ 1+z)
    rwa [Real.rpow_add hp, Real.rpow_one] at h
  have hsq : 121 * H^2 * (H^τ)^6 / Q H σ = (11 * (H * H^z))^2 := by
    rw [Q, mul_pow, mul_pow, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le]
    push_cast
    rw [show (121 : ℝ) = 11^2 by norm_num, mul_assoc, mul_div_assoc, mul_div_assoc,
      ← Real.rpow_sub hp]
    congr 3
    unfold z
    ring
  have hab : |X| ≤ 11 * (H * H^z) := by
    have heq := Real.sqrt_le_sqrt (hx.trans_eq hsq)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at heq
  calc
    _ ≤ (14 * (H*H^z)) / (κ * H) :=
      div_le_div₀ (by positivity) (by linarith) (mul_pos κ_pos hp) (Z_lower hp)
    _ = (14 / κ) * H^z := by have hk := κ_pos; field_simp

end Minor

namespace Profile
open Minor

theorem minor_estimate (u : Profile) : u.MinorEstimate := by
  intro σ hs hs' ε hε
  let τ := min (ε/4) (1/2)
  have ht : 0 < τ := lt_min (by positivity) (by norm_num)
  have ht' : τ ≤ 1 := (min_le_right _ _).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have hτε : τ ≤ ε/4 := min_le_left _ _
  have hk := κ_pos
  refine ⟨14/κ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), truncation_bound u hs hs' ht ht',
    u.total_eventually_pos, tail_small ht] with H hh hx hu htail
  intro θ r hq hq' _ hr
  have hp : 0 < H := by linarith
  apply (F_bound u hp (Real.rpow_pos_of_pos hp τ) hu htail θ).trans
  apply (Minor.finish hs ht hh (hx θ r hq hq' hr)).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh
    (by linarith)) (by positivity)

theorem main_of_major (u : Profile) (h : u.MajorEstimate) : PowerSaving ∧ Sarkozy :=
  u.main_of_arcs h u.minor_estimate

end Profile
end TwoSquares
