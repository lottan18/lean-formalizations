import LottTheorems.Cubes.DivisorCubicMean
import LottTheorems.Cubes.Ramanujan
import Mathlib.Algebra.Ring.Periodic

/-! # The rational coefficient in Lemma 4.2

Expand the Ramanujan weight as a sum over divisors and average on a common
period of the weight and the phase. The averages on two periods agree by
summing over a common multiple.
-/

namespace LottTheorems.Cubes
noncomputable section
open Finset ArithmeticFunction

/-- For d | D(q), d divides q and the mixed sum can be averaged modulo q. -/
def rationalMixedMean {q : ℕ} [NeZero q] (a : ZMod q) (d : ℕ) : ℂ :=
  completeCubicMean a (fun x => ((ramanujanProduct d x.val : ℝ) : ℂ))

private lemma period_sum_mul (g : ℕ → ℂ) {p : ℕ} (hp : Function.Periodic g p) (k : ℕ) :
    (∑ j ∈ range (k*p), g j) = (k : ℂ) * ∑ j ∈ range p, g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    exact sum_congr rfl fun j _ ↦ by simpa [Nat.add_comm] using hp.nat_mul k j

private lemma period_averages_eq (g : ℕ → ℂ) {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hmper : Function.Periodic g m) (hqper : Function.Periodic g q) :
    (∑ j ∈ range m, g j) / (m : ℂ) = (∑ j ∈ range q, g j) / (q : ℂ) := by
  have h := period_sum_mul g hmper q
  rw [Nat.mul_comm, period_sum_mul g hqper m] at h
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  apply (div_eq_div_iff hm' hq').mpr
  linear_combination -h

private lemma sum_scaled_multiples {f m : ℕ} (hf : 0 < f) (v : ℕ → ℂ) :
    (∑ n ∈ range (f*m), (if f ∣ n then (f : ℂ) else 0) * v n) =
      (f : ℂ) * ∑ j ∈ range m, v (f*j) := by
  classical
  have hsub : (∑ j ∈ range m, v (f*j)) = ∑ n ∈ (range (f*m)).filter (f ∣ ·), v n := by
    apply sum_bij (fun (j : ℕ) _ ↦ f*j)
    · intro j hj
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hf),
        dvd_mul_right _ _⟩
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hf hij
    · intro n hn
      obtain ⟨h, j, rfl⟩ := mem_filter.mp hn
      exact ⟨j, mem_range.mpr ((Nat.mul_lt_mul_left hf).mp (mem_range.mp h)), rfl⟩
    · simp
  rw [hsub, mul_sum, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : f ∣ n <;> simp [hn]

/-- On a complete common period, the normalized divisor indicator picks out
the phase on multiples of f with exactly the uniform residue average. -/
theorem divisible_complete_mean {L f q : ℕ} [NeZero q] (hL : 0 < L)
    (hfL : f ∣ L) (hqL : q ∣ L) (v : ZMod q → ℂ) :
    (∑ n ∈ range L, (if f ∣ n then (f : ℂ) else 0) * v n) / (L : ℂ) =
      (∑ x : ZMod q, v ((f : ZMod q) * x)) / (q : ℂ) := by
  obtain ⟨m, rfl⟩ := hfL
  have hf : 0 < f := Nat.pos_of_mul_pos_right hL
  have hm : 0 < m := Nat.pos_of_mul_pos_left hL
  let g : ℕ → ℂ := fun j ↦ v ((f*j : ℕ) : ZMod q)
  have hz : (↑(f*m) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqL
  have hpm : Function.Periodic g m := by
    intro j
    simp only [g, Nat.mul_add, Nat.cast_add, hz, add_zero]
  have hpq : Function.Periodic g q := by
    intro j
    simp [g, Nat.cast_mul, Nat.cast_add]
  rw [sum_scaled_multiples hf, Nat.cast_mul, sum_zmod_repr]
  change (f : ℂ) * (∑ j ∈ range m, g j) / ((f : ℂ)*m) = _
  rw [mul_div_mul_left _ _ (show (f : ℂ) ≠ 0 by exact_mod_cast hf.ne')]
  simpa only [g, Nat.cast_mul] using period_averages_eq g hm (NeZero.pos q) hpm hpq

/-- Equation (16) inside a complete cubic average. The modulus of averaging
can be any positive common multiple of d and q, including their lcm. -/
theorem ramanujanCubicMean_eq_divisor_sum {d q L : ℕ} [NeZero q] (a : ZMod q)
    (hd : d ≠ 0) (hL : 0 < L) (hdL : d ∣ L) (hqL : q ∣ L) :
    (∑ n ∈ range L, (ramanujanProduct d n : ℂ) *
        ZMod.stdAddChar (a*(n : ZMod q)^3)) / (L : ℂ) =
      ∑ f ∈ d.divisors, (moebius (d/f) : ℂ) * divisorCubicMean a f := by
  classical
  let v : ZMod q → ℂ := fun x ↦ ZMod.stdAddChar (a*x^3)
  have expand (n : ℕ) : (ramanujanProduct d n : ℂ) * v n =
      ∑ f ∈ d.divisors, (moebius (d/f) : ℂ) *
        ((if f ∣ n then (f : ℂ) else 0) * v n) := by
    rw [ramanujanProduct_eq_divisor_sum hd, Complex.ofReal_sum, sum_mul]
    apply sum_congr rfl
    intro f _
    by_cases h : f ∣ n
    · simp [h]
      ring
    · simp [h]
  change (∑ n ∈ range L, (ramanujanProduct d n : ℂ) * v n) / (L : ℂ) = _
  simp_rw [expand]
  rw [sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro f hf
  rw [← mul_sum, mul_div_assoc, divisible_complete_mean hL ((Nat.dvd_of_mem_divisors hf).trans hdL) hqL v]
  rfl

/-- The canonical complete-period identity, including d that do not divide q. -/
theorem ramanujanCubicMean_lcm_eq_divisor_sum {q d : ℕ} [NeZero q] (a : ZMod q) (hd : d ≠ 0) :
    (∑ n ∈ range (Nat.lcm d q), (ramanujanProduct d n : ℂ) *
        ZMod.stdAddChar (a*(n : ZMod q)^3)) / (Nat.lcm d q : ℕ) =
      ∑ f ∈ d.divisors, (moebius (d/f) : ℂ) * divisorCubicMean a f :=
  ramanujanCubicMean_eq_divisor_sum a hd (Nat.lcm_pos (Nat.pos_of_ne_zero hd) (NeZero.pos q))
    (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)

/-- For d dividing q, this is the normalized q-average used in the completed
rational sum of Section 3. -/
theorem rationalMixedMean_eq_divisorCubicMean_sum {q d : ℕ} [NeZero q]
    (a : ZMod q) (hdq : d ∣ q) :
    rationalMixedMean a d =
      ∑ f ∈ d.divisors, (moebius (d/f) : ℂ) * divisorCubicMean a f := by
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) hdq
  rw [rationalMixedMean, completeCubicMean, sum_zmod_repr]
  calc
    _ = (∑ n ∈ range q, (ramanujanProduct d n : ℂ) *
        ZMod.stdAddChar (a*(n : ZMod q)^3)) / (q : ℂ) := by
      congr 1
      apply sum_congr rfl
      intro n hn
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)]
    _ = _ := ramanujanCubicMean_eq_divisor_sum a hd (NeZero.pos q) hdq dvd_rfl

end
end LottTheorems.Cubes
