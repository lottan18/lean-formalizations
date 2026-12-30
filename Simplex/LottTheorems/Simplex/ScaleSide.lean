import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The side length chosen in Section 9 after (9.5) -/

namespace LottTheorems.Simplex
open Filter
noncomputable section

def gridSide (L : ℕ) (c N t : ℝ) : ℕ := ⌊c*N/t^(L+3)⌋₊

/-- The floor retains at least half the target whenever the target exceeds two. -/
theorem gridSide_bounds (L : ℕ) {c N t : ℝ} (h : 2 ≤ c*N/t^(L+3)) :
    1 ≤ gridSide L c N t ∧ c*N/(2*t^(L+3)) ≤ (gridSide L c N t : ℝ) ∧
      (gridSide L c N t : ℝ) ≤ c*N/t^(L+3) := by
  unfold gridSide
  have hfloor := Nat.lt_floor_add_one (c*N/t^(L+3))
  refine ⟨(Nat.one_le_floor_iff _).2 (by linarith), ?_, Nat.floor_le (by linarith)⟩
  rw [mul_comm 2, ← div_div]
  linarith

/-- The floor condition holds uniformly on t≤A N^κ once κ(L+3)<1. -/
theorem eventually_gridSide_large (L : ℕ) {c A κ : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hκ : κ*(L+3:ℕ) < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 0 < t → t ≤ A*(N:ℝ)^κ → 2 ≤ c*N/t^(L+3) := by
  let m := L+3
  have hx : 0 < 1-κ*(m:ℝ) := sub_pos.mpr hκ
  have hlim := (tendsto_rpow_atTop hx).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ), hlim.eventually (eventually_ge_atTop (2*A^m/c))] with N hN hbound
  have hNp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change 2*A^m/c ≤ (N:ℝ)^(1-κ*(m:ℝ)) at hbound
  rw [Real.rpow_sub hNp, Real.rpow_one, Real.rpow_mul hNp.le, Real.rpow_natCast] at hbound
  intro t ht hcap
  have ht' : 0 < t^m := pow_pos ht _
  change 2 ≤ c*N/t^m
  apply (le_div_iff₀ ht').2
  have hpow := pow_le_pow_left₀ ht.le hcap m
  rw [mul_pow] at hpow
  have he := (div_le_div_iff₀ hc (pow_pos (Real.rpow_pos_of_pos hNp κ) m)).1 hbound
  calc
    2*t^m ≤ 2*(A^m*((N:ℝ)^κ)^m) := by linarith only [hpow]
    _ ≤ c*N := by linarith only [he]

/-- The floor choice gives the cap for the density multiplier as well as qℓ/N≤c. -/
theorem gridSide_scale (L : ℕ) {c N t q : ℝ} (hc : 0 < c) (hN : 0 < N)
    (ht : 1 ≤ t) (hq : 0 ≤ q) (hqt : q ≤ t) (hlarge : 2 ≤ c*N/t^(L+3)) :
    N/(gridSide L c N t : ℝ) ≤ (2/c)*t^(L+3) ∧ q*(gridSide L c N t : ℝ)/N ≤ c := by
  obtain ⟨hs, hlo, hhi⟩ := gridSide_bounds L hlarge
  have hsp : (0:ℝ) < gridSide L c N t := by exact_mod_cast (show 0 < gridSide L c N t by omega)
  have htp : 0 < t^(L+3) := pow_pos (zero_lt_one.trans_le ht) _
  constructor
  · apply (div_le_iff₀ hsp).2
    have h := (div_le_iff₀ (by positivity : (0:ℝ) < 2*t^(L+3))).1 hlo
    apply (mul_le_mul_iff_left₀ hc).mp
    calc
      N*c = c*N := mul_comm _ _
      _ ≤ _ := h
      _ = _ := by field_simp
  · apply (div_le_iff₀ hN).2
    have hqt' : q ≤ t^(L+3) := hqt.trans (by simpa only [pow_one] using (pow_le_pow_right₀ ht (show 1 ≤ L+3 by omega)))
    calc
      _ ≤ t^(L+3)*(c*N/t^(L+3)) := mul_le_mul hqt' hhi (by positivity) htp.le
      _ = _ := mul_div_cancel₀ _ htp.ne'

/-- The last term in (9.6) is at most c/t^(L+2), with t=q(1+N²‖θ‖). -/
theorem gridSide_displacement (L : ℕ) {c N r q : ℝ} (hc : 0 ≤ c) (hN : 0 ≤ N)
    (hr : 0 ≤ r) (hq : 0 < q) :
    let t := q*(1+N^2*r)
    N*r*q*(gridSide L c N t : ℝ) ≤ c/t^(L+2) := by
  dsimp only
  let t := q*(1+N^2*r)
  have ht : 0 < t := by dsimp [t]; positivity
  have hfloor : (gridSide L c N t : ℝ) ≤ c*N/t^(L+3) := Nat.floor_le (by positivity)
  have hle : N^2*r*q ≤ t := by dsimp [t]; nlinarith only [hq.le]
  change N*r*q*(gridSide L c N t : ℝ) ≤ c/t^(L+2)
  calc
    _ ≤ (N*r*q)*(c*N/t^(L+3)) := mul_le_mul_of_nonneg_left hfloor (by positivity)
    _ = (N^2*r*q)*c/t^(L+3) := by ring
    _ ≤ t*c/t^(L+3) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hc) (pow_nonneg ht.le _)
    _ = c/t^(L+2) := by rw [show L+3 = L+2+1 by omega, pow_succ]; field_simp

/-- On the real major-arc box, t is bounded by (1+C)Q whenever N²≤CR². -/
theorem major_parameter_le {q Q R N r C : ℝ} (hq : 0 < q) (hQ : q ≤ Q) (hR : 0 < R)
    (hr : 0 ≤ r) (hbox : r ≤ Q/(q*R^2)) (hscale : N^2 ≤ C*R^2) :
    q ≤ q*(1+N^2*r) ∧ q*(1+N^2*r) ≤ (1+C)*Q := by
  have hC : 0 ≤ C := by
    by_contra! h
    exact (not_lt_of_ge (sq_nonneg N)) (hscale.trans_lt (mul_neg_of_neg_of_pos h (sq_pos_of_pos hR)))
  have hbox' := (le_div_iff₀ (mul_pos hq (sq_pos_of_pos hR))).1 hbox
  constructor
  · nlinarith only [mul_nonneg (sq_nonneg N) (mul_nonneg hq.le hr)]
  · calc
      q*(1+N^2*r) = q+(N^2)*(r*q) := by ring
      _ ≤ q+(C*R^2)*(r*q) := add_le_add_right (mul_le_mul_of_nonneg_right hscale (mul_nonneg hr hq.le)) q
      _ = q+C*(r*(q*R^2)) := by ring
      _ ≤ Q+C*Q := add_le_add hQ (mul_le_mul_of_nonneg_left hbox' hC)
      _ = _ := by ring

end
end LottTheorems.Simplex
