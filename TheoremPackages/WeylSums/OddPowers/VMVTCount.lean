import OddPowers.VMVTCountEnergy
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite

/-! Passing from critical decoupling on a finite frequency grid
to the mean value in the integer box [1,X]. We take the first
power of p strictly greater than X as the terminal scale. -/

noncomputable section
open Finset Real
namespace OddPowers.VMVT

namespace Grid

variable {p d s H X : ℕ}

theorem apply_linear (hp : p.Prime) (hd : 1 ≤ d) (hs : 2*s=d*(d+1))
    {L : ℝ} (h : Linear p d H L) (hx : X < p^H) :
    (VMVT.count d s X : ℝ) ≤ L * (X:ℝ)^s := by
  let _ : NeZero (p^(d*H)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hh := h id (weight d (p^(d*H))) (wave d (p^(d*H))) (Icc 1 X)
    (fun _ => 1) 1 weight_nonneg (fun _ => zero_le_one) zero_le_one (rich hp _)
    (blocks hd hx)
  have ht : tri d = s := by
    have := twice_tri d
    unfold power at this
    omega
  apply (count_le_energy hs (p^(d*H)) X).trans
  simpa [mass,Nat.card_Icc,ht] using hh

theorem loss_bound (hp : p.Prime) (hX : 1 ≤ X) {ε : ℝ} (hε : 0 < ε) :
    Real.exp (ε * log p * (Nat.clog p (X+1))) ≤ (p:ℝ)^ε * (X:ℝ)^ε := by
  let H := Nat.clog p (X+1)
  have hH : 1 ≤ H := by
    change 0 < Nat.clog p (X+1)
    rw [Nat.lt_clog_iff_pow_lt hp.one_lt,pow_zero]
    omega
  have hle : p^H ≤ p * X := by
    have hh : p^(H-1) < X+1 := Nat.pow_lt_of_lt_clog (by change H-1 < H; omega)
    rw [← Nat.sub_add_cancel hH,pow_succ']
    exact Nat.mul_le_mul_left _ (by omega)
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  calc
    _ = ((p:ℝ)^H)^ε := by
      rw [Real.rpow_def_of_pos (by positivity),Real.log_pow]
      unfold H
      congr 1
      ring
    _ ≤ ((p:ℝ)*X)^ε := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) hε.le
    _ = _ := Real.mul_rpow hp'.le (by positivity)

end Grid

theorem meanValue_of_critical (d s : ℕ) (hd : 2 ≤ d) (hs : 2*s=d*(d+1))
    (h : ∀ p : ℕ, p.Prime → d < p → Critical p d) : MeanValue d s := by
  obtain ⟨p,hp',hp⟩ := Nat.exists_infinite_primes (d+1)
  intro ε hε
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨C,hC,hL⟩ := h p hp hp' _ (mul_pos hε hl)
  have hc := zero_lt_one.trans_le hC
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  refine ⟨C * (p:ℝ)^ε,by positivity,?_⟩
  intro X hX
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have hu : X < p^(Nat.clog p (X+1)) := Nat.le_pow_clog hp.one_lt _
  apply (Grid.apply_linear hp (by omega) hs (hL _) hu).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Grid.loss_bound hp hX hε) hc.le)
    (show 0 ≤ (X:ℝ)^s by positivity)).trans_eq
  rw [rpow_add hx,rpow_natCast]
  ring

end OddPowers.VMVT
end
