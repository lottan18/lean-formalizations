import OddPowers.VMVTAllGrid

/-! All moment orders in the Vinogradov estimate. Below the
critical index, apply Hölder on a probability space. Above it,
bound the remaining copies of the exponential sum by X.
The resulting constant works for all moment orders at once. -/

noncomputable section
open Finset Real
namespace OddPowers.VMVT

theorem uniform_mean_value (d : ℕ) (hd : 1 ≤ d)
    (h : ∀ p : ℕ, p.Prime → d < p → Critical p d) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 1≤X → ∀ s : ℕ,
      (VMVT.count d s X:ℝ) ≤ C * (X:ℝ)^ε * (X:ℝ)^(max s (2*s-tri d)) := by
  obtain ⟨p,hp',hp⟩ := Nat.exists_infinite_primes (d+1)
  have hl : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨C,hC,hL⟩ := h p hp hp' _ (mul_pos hε hl)
  have hc := zero_lt_one.trans_le hC
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  refine ⟨C*(p:ℝ)^ε,by positivity,?_⟩
  intro X hX s
  let H := Nat.clog p (X+1)
  have hx : X < p^H := Nat.le_pow_clog hp.one_lt _
  let _ : NeZero (p^(d*H)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ht : 0 < tri d := (show 1 ≤ tri 1 by decide).trans (tri_mono hd)
  have hn : 1 ≤ C * Real.exp (ε * log p * H) :=
    one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp (by positivity))
  apply (AllMoments.count_le d (p^(d*H)) s X).trans
  apply (AllMoments.any_s ht hn (AllMoments.critical_grid hp hd (hL H) hx) s).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_assoc C ((p:ℝ)^ε)]
  exact mul_le_mul_of_nonneg_left (Grid.loss_bound hp hX hε) hc.le

theorem meanValue_of_critical_all (d s : ℕ) (hd : 1 ≤ d) (hs : 2*s=d*(d+1))
    (h : ∀ p : ℕ, p.Prime → d < p → Critical p d) : MeanValue d s := by
  intro ε hε
  obtain ⟨C,hC,hb⟩ := uniform_mean_value d hd h ε hε
  refine ⟨C,hC,?_⟩
  intro X hX
  have ht := twice_tri d
  unfold power at ht
  apply (hb X hX s).trans_eq
  rw [show max s (2*s-tri d) = s by omega,rpow_add (Nat.cast_pos.mpr hX),rpow_natCast]
  ring

theorem all_moments (d : ℕ) (hd : 1 ≤ d)
    (h : ∀ p : ℕ, p.Prime → d < p → Critical p d) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 1≤X → ∀ s : ℕ,
      (VMVT.count d s X:ℝ) ≤ C * (X:ℝ)^ε *
        ((X:ℝ)^s + (X:ℝ)^((2:ℝ)*s-(tri d:ℝ))) := by
  obtain ⟨C,hC,hb⟩ := uniform_mean_value d hd h ε hε
  refine ⟨C,hC,?_⟩
  intro X hX s
  apply (hb X hX s).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total s (tri d) with hl|hl
  · rw [max_eq_left (by omega : 2*s-tri d ≤ s)]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right (by omega : s ≤ 2*s-tri d),←Real.rpow_natCast,
      Nat.cast_sub (show tri d≤2*s by omega),Nat.cast_mul,Nat.cast_ofNat]
    exact le_add_of_nonneg_left (by positivity)

end OddPowers.VMVT
end
