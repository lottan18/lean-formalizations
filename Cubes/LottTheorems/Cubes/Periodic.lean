import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

/-! # The periodic discrepancy in Lemma 4.2

The sum along the multiples of a divisor has mean given by a complete cubic
sum. Only the incomplete final period contributes to the discrepancy.
-/

namespace LottTheorems.Cubes
open Finset
noncomputable section

private lemma sum_multiples_range (f : ℕ) (g : ℕ → ℂ) (t : ℕ) :
    (∑ n ∈ range t, if f ∣ n + 1 then g ((n + 1) / f) else 0) =
      ∑ j ∈ range (t / f), g (j + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih]
    by_cases h : f ∣ t + 1
    · simp [h, Nat.succ_div_of_dvd h, sum_range_succ]
    · simp [h, Nat.succ_div_of_not_dvd h]

private lemma norm_partial_phase_le (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (m : ℕ) :
    ‖∑ j ∈ range m, g j‖ ≤ (m : ℝ) := by
  calc
    _ ≤ ∑ j ∈ range m, ‖g j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range m, (1 : ℝ) := sum_le_sum fun j _ ↦ hg j
    _ = _ := by simp

private lemma sum_period_blocks {q : ℕ} (g : ℕ → ℂ) (hg : Function.Periodic g q)
    (k r : ℕ) :
    (∑ j ∈ range (q * k + r), g j) =
      (k : ℂ) * (∑ j ∈ range q, g j) + ∑ j ∈ range r, g j := by
  have shift (k n : ℕ) : g (q * k + n) = g n := by
    simpa [nsmul_eq_mul, Nat.mul_comm, Nat.add_comm] using (hg.nsmul k n)
  rw [sum_range_add, sum_congr rfl (fun j _ ↦ shift k j)]
  congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_congr rfl (fun j _ ↦ shift k j), Nat.cast_succ]
    ring

/-- The mean over the representatives from one through the period. -/
def periodMean (q : ℕ) (phase : ℕ → ℂ) : ℂ :=
  (∑ j ∈ range q, phase (j + 1)) / (q : ℂ)

private lemma norm_periodMean_le {q : ℕ} (hq : 0 < q) (phase : ℕ → ℂ)
    (hphase : ∀ n, ‖phase n‖ ≤ 1) : ‖periodMean q phase‖ ≤ 1 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [periodMean, norm_div, Complex.norm_natCast, div_le_one hqr]
  exact norm_partial_phase_le (fun j ↦ phase (j + 1)) (fun j ↦ hphase (j + 1)) q

/-- Periodic partial sums in the proof of Lemma 4.2, with an explicit bound
for every integer cutoff, including the interval shorter than one period. -/
theorem norm_sum_multiples_sub_mean {f q : ℕ} (hf : 0 < f) (hq : 0 < q)
    (phase : ℕ → ℂ) (hp : Function.Periodic phase q) (hphase : ∀ n, ‖phase n‖ ≤ 1)
    (t : ℕ) :
    ‖(f : ℂ) * (∑ n ∈ range t, if f ∣ n + 1 then phase ((n + 1) / f) else 0) -
      (t : ℂ) * periodMean q phase‖ ≤ 2 * (f : ℝ) * (q : ℝ) := by
  let k := t / f / q
  let r := t / f % q
  let s := t % f
  have hm : q * k + r = t / f := Nat.div_add_mod (t / f) q
  have ht : f * (q * k + r) + s = t := by rw [hm]; exact Nat.div_add_mod t f
  have hr : r < q := Nat.mod_lt _ hq
  have hs : s < f := Nat.mod_lt _ hf
  have hrem : f * r + s ≤ f * q := by
    have h := Nat.mul_le_mul_left f (show r + 1 ≤ q from hr)
    rw [Nat.mul_add_one] at h
    omega
  have hqr : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmean : (∑ j ∈ range q, phase (j + 1)) = (q : ℂ) * periodMean q phase := by
    unfold periodMean
    field_simp
  have hshift : Function.Periodic (fun j ↦ phase (j + 1)) q := by
    intro j
    simpa only [Nat.add_right_comm j q 1] using hp (j + 1)
  have htc : (f : ℂ) * ((q : ℂ) * k + r) + s = t := by exact_mod_cast ht
  rw [sum_multiples_range f, ← hm, sum_period_blocks _ hshift, hmean, ← htc]
  have cancel : (f : ℂ) * ((k : ℂ) * ((q : ℂ) * periodMean q phase) +
      ∑ j ∈ range r, phase (j + 1)) -
      ((f : ℂ) * ((q : ℂ) * k + r) + s) * periodMean q phase =
      (f : ℂ) * (∑ j ∈ range r, phase (j + 1)) -
        (↑(f * r + s) : ℂ) * periodMean q phase := by push_cast; ring
  rw [cancel]
  calc
    _ ≤ ‖(f : ℂ) * (∑ j ∈ range r, phase (j+1))‖ +
        ‖(↑(f * r + s) : ℂ) * periodMean q phase‖ := norm_sub_le _ _
    _ ≤ (f : ℝ) * r + ↑(f * r + s) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (norm_partial_phase_le (fun j ↦ phase (j+1)) (fun j ↦ hphase (j+1)) r)
          (Nat.cast_nonneg f)
      · simpa using mul_le_mul_of_nonneg_left (norm_periodMean_le hq phase hphase)
          (Nat.cast_nonneg (α := ℝ) (f*r+s))
    _ ≤ 2 * (f : ℝ) * q := by
      have h1 : (f : ℝ) * r ≤ (f : ℝ) * q := by gcongr
      have h2 : (↑(f*r+s) : ℝ) ≤ (f : ℝ) * q := by exact_mod_cast hrem
      linarith

/-- The floor error from a real cutoff is at most one. -/
theorem norm_sum_multiples_sub_mean_real {f q : ℕ} (hf : 0 < f) (hq : 0 < q)
    (phase : ℕ → ℂ) (hp : Function.Periodic phase q) (hphase : ∀ n, ‖phase n‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(f : ℂ) * (∑ n ∈ range ⌊t⌋₊, if f ∣ n + 1 then phase ((n + 1) / f) else 0) -
      (t : ℂ) * periodMean q phase‖ ≤ 2 * (f : ℝ) * (q : ℝ) + 1 := by
  let B : ℂ := (f : ℂ) * (∑ n ∈ range ⌊t⌋₊, if f ∣ n + 1 then phase ((n + 1) / f) else 0)
  let M := periodMean q phase
  change ‖B - (t : ℂ) * M‖ ≤ _
  have heq : B - (t : ℂ) * M =
      (B - (⌊t⌋₊ : ℂ) * M) - ((t - ↑⌊t⌋₊ : ℝ) : ℂ) * M := by push_cast; ring
  have hfrac : ‖((t - ↑⌊t⌋₊ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
    linarith [Nat.lt_floor_add_one t]
  rw [heq]
  calc
    _ ≤ ‖B - (⌊t⌋₊ : ℂ) * M‖ + ‖((t - ↑⌊t⌋₊ : ℝ) : ℂ) * M‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      apply add_le_add (norm_sum_multiples_sub_mean hf hq phase hp hphase _)
      simpa using mul_le_mul hfrac (norm_periodMean_le hq phase hphase)
        (norm_nonneg M) (by norm_num : (0 : ℝ) ≤ 1)

/-- The representatives from one through q give the finite mean on ZMod q. -/
theorem periodMean_zmod {q : ℕ} [NeZero q] (g : ZMod q → ℂ) :
    periodMean q (fun n ↦ g n) = (∑ x : ZMod q, g x) / (q : ℂ) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    unfold periodMean
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ i : Fin (q + 1), g (ZMod.finEquiv (q + 1) i + 1) := by
        apply sum_congr rfl
        intro i _
        have hi : (i.val : ZMod (q + 1)) = ZMod.finEquiv (q + 1) i := Fin.cast_val_eq_self i
        simp only [Nat.cast_add, Nat.cast_one, hi]
      _ = ∑ x : ZMod (q + 1), g (x + 1) :=
        Equiv.sum_comp (ZMod.finEquiv (q + 1)).toEquiv (fun x ↦ g (x + 1))
      _ = _ := Equiv.sum_comp (Equiv.addRight (1 : ZMod (q + 1))) g

/-- The complete cubic residue average in Lemma 4.2 controls the partial
sums of the original cubic phase on the positive multiples of a divisor. -/
theorem norm_sum_divisible_cubic_sub_mean {f q : ℕ} (hf : 0 < f) [NeZero q]
    (a : ZMod q) (t : ℕ) :
    ‖(f : ℂ) * (∑ n ∈ range t, if f ∣ n + 1 then
        ZMod.stdAddChar (a * ((n + 1 : ℕ) : ZMod q) ^ 3) else 0) -
      (t : ℂ) * ((∑ x : ZMod q, ZMod.stdAddChar (a * ((f : ZMod q) * x) ^ 3)) /
        (q : ℂ))‖ ≤ 2 * (f : ℝ) * (q : ℝ) := by
  let g : ZMod q → ℂ := fun x ↦ ZMod.stdAddChar (a * ((f : ZMod q) * x)^3)
  have hp : Function.Periodic (fun n : ℕ ↦ g (n : ZMod q)) q := by
    intro n
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
  have hg (j : ℕ) : ‖g (j : ZMod q)‖ ≤ 1 := by simp [g, ZMod.stdAddChar_apply, Circle.norm_coe]
  have h := norm_sum_multiples_sub_mean hf (NeZero.pos q) _ hp hg t
  rw [periodMean_zmod] at h
  have hreindex (n : ℕ) (hn : f ∣ n + 1) :
      ZMod.stdAddChar (a * ((n + 1 : ℕ) : ZMod q) ^ 3) = g (((n + 1) / f : ℕ) : ZMod q) := by
    unfold g
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hn]
  have hs : (∑ n ∈ range t, if f ∣ n + 1 then
      ZMod.stdAddChar (a * ((n + 1 : ℕ) : ZMod q) ^ 3) else 0) =
      ∑ n ∈ range t, if f ∣ n + 1 then g (((n + 1) / f : ℕ) : ZMod q) else 0 := by
    apply sum_congr rfl
    intro n _
    by_cases hn : f ∣ n + 1
    · simp only [if_pos hn, hreindex n hn]
    · simp only [if_neg hn]
  rw [hs]
  exact h

end
end LottTheorems.Cubes
