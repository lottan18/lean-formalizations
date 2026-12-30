import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The truncated Möbius weights

This file formalizes the finite inversion and cost estimates in the manuscript.
There are no assumptions on the signs of the resulting dilation weights.
-/

open Finset
open scoped BigOperators

namespace Squares

/-- The signed dilation weights, with the positive-index cutoff written explicitly. -/
noncomputable def mobiusWeight (V : ℕ) (b : ℕ → ℝ) (v : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 V, if v ∣ d then (ArithmeticFunction.moebius (d / v) : ℝ) * b d else 0

/-- Equivalently, the weights are indexed by the complementary factor. -/
theorem mobiusWeight_eq_sum (V : ℕ) (b : ℕ → ℝ) (v : ℕ) (hv : 0 < v) :
    mobiusWeight V b v =
      ∑ k ∈ Icc 1 (V / v), (ArithmeticFunction.moebius k : ℝ) * b (v * k) := by
  rw [mobiusWeight, ← sum_filter]
  apply Finset.sum_bij (fun d _ => d / v)
  · intro d hd
    obtain ⟨hd, hvd⟩ := mem_filter.mp hd
    obtain ⟨hd0, hdV⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd0 hvd) hv, Nat.div_le_div_right hdV⟩
  · intro d hd e he h
    have hdv := (mem_filter.mp hd).2
    have hev := (mem_filter.mp he).2
    calc
      d = v * (d / v) := (Nat.mul_div_cancel' hdv).symm
      _ = v * (e / v) := congrArg (fun k => v * k) h
      _ = e := Nat.mul_div_cancel' hev
  · intro k hk
    obtain ⟨hk0, hkV⟩ := mem_Icc.mp hk
    refine ⟨v * k, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right v k⟩, ?_⟩
    · exact Nat.mul_pos hv hk0
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hv).mp hkV
    · exact Nat.mul_div_right _ hv
  · intro d hd
    rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]

/-- Möbius cancellation on a divisibility interval, including a prescribed lower endpoint. -/
theorem moebius_divisor_interval (d n : ℕ) (hn : 0 < n) :
    (∑ v ∈ n.divisors,
      if d ∣ v then (ArithmeticFunction.moebius (n / v) : ℝ) else 0) =
    if n = d then 1 else 0 := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun v => if v = d then (1 : ℝ) else 0)
    (g := fun v => if d ∣ v then (1 : ℝ) else 0)).mp
      (by intro m hm; simp [Nat.mem_divisors, ne_of_gt hm]) n hn
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y =>
    (ArithmeticFunction.moebius x : ℝ) * (if d ∣ y then 1 else 0))] at hinv
  simpa [mul_ite] using hinv

/-- The divisor filter can be extended to the common cutoff without changing a sum. -/
theorem divisors_eq_filter_cutoff {n V : ℕ} (hn : 0 < n) (hnV : n ≤ V) :
    n.divisors = (Icc 1 V).filter (fun v => v ∣ n) := by
  ext v
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hvn, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hvn hn, (Nat.le_of_dvd hn hvn).trans hnV⟩, hvn⟩
  · rintro ⟨_, hvn⟩
    exact ⟨hvn, hn.ne'⟩

/-- Genuine finite Möbius inversion: the weights sum to `b d` over multiples of `d`. -/
theorem sum_mobiusWeight_multiples (V : ℕ) (b : ℕ → ℝ) (d : ℕ)
    (hd : 1 ≤ d) (hdV : d ≤ V) :
    (∑ v ∈ Icc 1 V, if d ∣ v then mobiusWeight V b v else 0) = b d := by
  simp only [mobiusWeight, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  calc
    (∑ n ∈ Icc 1 V, ∑ v ∈ Icc 1 V,
        if d ∣ v then (if v ∣ n then (ArithmeticFunction.moebius (n / v) : ℝ) * b n else 0) else 0)
      = ∑ n ∈ Icc 1 V, (if n = d then 1 else 0) * b n := by
        apply sum_congr rfl
        intro n hn
        have hn0 : 0 < n := (mem_Icc.mp hn).1
        have hnV := (mem_Icc.mp hn).2
        rw [← moebius_divisor_interval d n hn0, divisors_eq_filter_cutoff hn0 hnV,
          sum_filter, sum_mul]
        apply sum_congr rfl
        intro v hv
        by_cases hdv : d ∣ v <;> by_cases hvn : v ∣ n <;> simp [hdv, hvn]
    _ = b d := by simp [ite_mul, hd, hdV]

/-- The same inversion formula, including the empty tail above the cutoff. -/
theorem sum_mobiusWeight_multiples_all (V : ℕ) (b : ℕ → ℝ) (d : ℕ)
    (hd : 0 < d) :
    (∑ v ∈ Icc 1 V, if d ∣ v then mobiusWeight V b v else 0) =
      if d ≤ V then b d else 0 := by
  by_cases hdV : d ≤ V
  · simpa [hdV] using sum_mobiusWeight_multiples V b d hd hdV
  · rw [if_neg hdV]
    apply sum_eq_zero
    intro v hv
    apply if_neg
    intro hdv
    exact hdV ((Nat.le_of_dvd (mem_Icc.mp hv).1 hdv).trans (mem_Icc.mp hv).2)

/-- Möbius cancellation over ordinary divisors. -/
theorem sum_moebius_divisors (n : ℕ) (hn : 0 < n) :
    (∑ e ∈ n.divisors, (ArithmeticFunction.moebius e : ℝ)) =
      if n = 1 then 1 else 0 := by
  have h := moebius_divisor_interval 1 n hn
  simp only [one_dvd, if_true] at h
  rw [Nat.sum_div_divisors n (fun e => (ArithmeticFunction.moebius e : ℝ))] at h
  exact h

/-- Inclusion-exclusion for the coprimality condition. -/
theorem coprime_indicator (v D : ℕ) (hD : 0 < D) :
    (if v.Coprime D then (1 : ℝ) else 0) =
      ∑ e ∈ D.divisors, if e ∣ v then (ArithmeticFunction.moebius e : ℝ) else 0 := by
  have hg : 0 < v.gcd D := Nat.gcd_pos_of_pos_right v hD
  have hs : (v.gcd D).divisors = D.divisors.filter (fun e => e ∣ v) := by
    ext e
    simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    simp [hg.ne', hD.ne', and_comm]
  have hm := sum_moebius_divisors (v.gcd D) hg
  rw [hs, sum_filter] at hm
  simpa only [Nat.coprime_iff_gcd_eq_one] using hm.symm

/-- Finite Möbius inclusion-exclusion for an arbitrary weighted coprime sum. -/
theorem sum_coprime_eq_moebius (s : Finset ℕ) (a : ℕ → ℝ) (D : ℕ) (hD : 0 < D) :
    (∑ v ∈ s, if v.Coprime D then a v else 0) =
      ∑ e ∈ D.divisors, (ArithmeticFunction.moebius e : ℝ) *
        ∑ v ∈ s, if e ∣ v then a v else 0 := by
  calc
    (∑ v ∈ s, if v.Coprime D then a v else 0)
      = ∑ v ∈ s, (∑ e ∈ D.divisors,
          if e ∣ v then (ArithmeticFunction.moebius e : ℝ) else 0) * a v := by
        apply sum_congr rfl
        intro v hv
        rw [← coprime_indicator v D hD]
        split_ifs <;> simp
    _ = ∑ e ∈ D.divisors, ∑ v ∈ s,
        (if e ∣ v then (ArithmeticFunction.moebius e : ℝ) else 0) * a v := by
          simp only [sum_mul]
          exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e he
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      by_cases hev : e ∣ v <;> simp [hev]

/-- Exact coprimality class of the truncated dilation weights. -/
theorem sum_coprime_mobiusWeight (V : ℕ) (b : ℕ → ℝ) (D : ℕ) (hD : 0 < D) :
    (∑ v ∈ Icc 1 V, if v.Coprime D then mobiusWeight V b v else 0) =
      ∑ e ∈ D.divisors, (ArithmeticFunction.moebius e : ℝ) *
        (if e ≤ V then b e else 0) := by
  rw [sum_coprime_eq_moebius _ _ _ hD]
  apply sum_congr rfl
  intro e he
  rw [sum_mobiusWeight_multiples_all V b e (Nat.pos_of_mem_divisors he)]

/-- Inclusion-exclusion for one gcd class. -/
theorem gcd_indicator (v D r : ℕ) (hD : 0 < D) (hr : 0 < r) (hrD : r ∣ D) :
    (if v.gcd D = r then (1 : ℝ) else 0) =
      ∑ e ∈ (D / r).divisors,
        if r * e ∣ v then (ArithmeticFunction.moebius e : ℝ) else 0 := by
  by_cases hrv : r ∣ v
  · have hDr : 0 < D / r := Nat.div_pos (Nat.le_of_dvd hD hrD) hr
    have hg : v.gcd D = r * ((v / r).gcd (D / r)) := by
      rw [Nat.gcd_div hrv hrD, Nat.mul_div_cancel' (Nat.dvd_gcd hrv hrD)]
    have hi : v.gcd D = r ↔ (v / r).Coprime (D / r) := by
      rw [Nat.coprime_iff_gcd_eq_one, hg]
      constructor
      · intro h
        exact Nat.eq_of_mul_eq_mul_left hr (h.trans (Nat.mul_one r).symm)
      · intro h
        simp [h]
    simp only [hi]
    rw [coprime_indicator (v / r) (D / r) hDr]
    simp only [Nat.dvd_div_iff_mul_dvd hrv]
  · have hg : v.gcd D ≠ r := by
      intro h
      exact hrv (h ▸ Nat.gcd_dvd_left v D)
    rw [if_neg hg]
    symm
    apply sum_eq_zero
    intro e he
    apply if_neg
    intro hrev
    exact hrv ((dvd_mul_right r e).trans hrev)

/-- Weighted inclusion-exclusion for a gcd class, before choosing the weights. -/
theorem sum_gcd_eq_moebius (s : Finset ℕ) (a : ℕ → ℝ) (D r : ℕ)
    (hD : 0 < D) (hr : 0 < r) (hrD : r ∣ D) :
    (∑ v ∈ s, if v.gcd D = r then a v else 0) =
      ∑ e ∈ (D / r).divisors, (ArithmeticFunction.moebius e : ℝ) *
        ∑ v ∈ s, if r * e ∣ v then a v else 0 := by
  calc
    (∑ v ∈ s, if v.gcd D = r then a v else 0)
      = ∑ v ∈ s, (∑ e ∈ (D / r).divisors,
          if r * e ∣ v then (ArithmeticFunction.moebius e : ℝ) else 0) * a v := by
        apply sum_congr rfl
        intro v hv
        rw [← gcd_indicator v D r hD hr hrD]
        split_ifs <;> simp
    _ = ∑ e ∈ (D / r).divisors, ∑ v ∈ s,
        (if r * e ∣ v then (ArithmeticFunction.moebius e : ℝ) else 0) * a v := by
          simp only [sum_mul]
          exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e he
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      by_cases hev : r * e ∣ v <;> simp [hev]

/-- The exact gcd-class identity used to group the complete quadratic sum. -/
theorem sum_gcd_mobiusWeight (V : ℕ) (b : ℕ → ℝ) (D r : ℕ)
    (hD : 0 < D) (hr : 0 < r) (hrD : r ∣ D) :
    (∑ v ∈ Icc 1 V, if v.gcd D = r then mobiusWeight V b v else 0) =
      ∑ e ∈ (D / r).divisors, (ArithmeticFunction.moebius e : ℝ) *
        (if r * e ≤ V then b (r * e) else 0) := by
  rw [sum_gcd_eq_moebius _ _ _ _ hD hr hrD]
  apply sum_congr rfl
  intro e he
  rw [sum_mobiusWeight_multiples_all V b (r * e)
    (Nat.mul_pos hr (Nat.pos_of_mem_divisors he))]

/-- Grouping a dilation average by gcd classes, in any real vector space.
Taking `E = ℂ` gives the algebraic regrouping used for complete sums. -/
theorem sum_gcd_grouped_mobiusWeight {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (V : ℕ) (b : ℕ → ℝ) (D : ℕ) (hD : 0 < D) (g : ℕ → E) :
    (∑ v ∈ Icc 1 V, mobiusWeight V b v • g (v.gcd D)) =
      ∑ r ∈ D.divisors,
        (∑ e ∈ (D / r).divisors, (ArithmeticFunction.moebius e : ℝ) *
          (if r * e ≤ V then b (r * e) else 0)) • g r := by
  have hmap : ∀ v ∈ Icc 1 V, v.gcd D ∈ D.divisors := by
    intro v hv
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right v D, hD.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro r hr
  have hr0 := Nat.pos_of_mem_divisors hr
  have hrD := (Nat.mem_divisors.mp hr).1
  rw [← sum_gcd_mobiusWeight V b D r hD hr0 hrD, ← sum_filter, sum_smul]
  apply sum_congr rfl
  intro v hv
  rw [(mem_filter.mp hv).2]

/-- Normalization of the signed weights follows from `b 1 = 1`. -/
theorem sum_mobiusWeight (V : ℕ) (b : ℕ → ℝ) (hV : 1 ≤ V) (hb : b 1 = 1) :
    (∑ v ∈ Icc 1 V, mobiusWeight V b v) = 1 := by
  simpa [hb] using sum_mobiusWeight_multiples V b 1 (by omega) hV

/-- A counting identity used for the coefficient cost. -/
theorem card_cutoff_multiples (V v : ℕ) :
    ((Icc 1 V).filter (fun d => v ∣ d)).card = V / v := by
  have hs : (Icc 1 V).filter (fun d => v ∣ d) =
      (range V.succ).filter (fun d => d ≠ 0 ∧ v ∣ d) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  rw [hs]
  exact Nat.card_multiples' V v

/-- Pointwise cost with the sharper integer quotient bound. -/
theorem abs_mobiusWeight_le_nat_div (V : ℕ) (b : ℕ → ℝ)
    (hb : ∀ d ∈ Icc 1 V, |b d| ≤ 1) (v : ℕ) :
    |mobiusWeight V b v| ≤ (V / v : ℕ) := by
  rw [mobiusWeight, ← sum_filter]
  calc
    |∑ d ∈ (Icc 1 V).filter (fun d => v ∣ d),
        (ArithmeticFunction.moebius (d / v) : ℝ) * b d|
      ≤ ∑ d ∈ (Icc 1 V).filter (fun d => v ∣ d),
        |(ArithmeticFunction.moebius (d / v) : ℝ) * b d| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (Icc 1 V).filter (fun d => v ∣ d), (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius (d / v) : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d / v))
      exact mul_le_one₀ hmu (abs_nonneg _) (hb d (mem_filter.mp hd).1)
    _ = (V / v : ℕ) := by simp [card_cutoff_multiples]

/-- Each weighted coefficient costs at most the cutoff. -/
theorem mul_abs_mobiusWeight_le (V : ℕ) (b : ℕ → ℝ)
    (hb : ∀ d ∈ Icc 1 V, |b d| ≤ 1) (v : ℕ) :
    (v : ℝ) * |mobiusWeight V b v| ≤ V := by
  calc
    (v : ℝ) * |mobiusWeight V b v| ≤ (v : ℝ) * (V / v : ℕ) :=
      mul_le_mul_of_nonneg_left (abs_mobiusWeight_le_nat_div V b hb v) (Nat.cast_nonneg _)
    _ ≤ V := by exact_mod_cast (Nat.mul_div_le V v)

/-- The pointwise estimate in the manuscript, with real division. -/
theorem abs_mobiusWeight_le (V : ℕ) (b : ℕ → ℝ)
    (hb : ∀ d ∈ Icc 1 V, |b d| ≤ 1) (v : ℕ) (hv : 0 < v) :
    |mobiusWeight V b v| ≤ (V : ℝ) / v := by
  apply (le_div_iff₀ (by exact_mod_cast hv : (0 : ℝ) < v)).mpr
  simpa [mul_comm] using mul_abs_mobiusWeight_le V b hb v

/-- The total weighted variation is at most `V²`. -/
theorem sum_mul_abs_mobiusWeight_le (V : ℕ) (b : ℕ → ℝ)
    (hb : ∀ d ∈ Icc 1 V, |b d| ≤ 1) :
    (∑ v ∈ Icc 1 V, (v : ℝ) * |mobiusWeight V b v|) ≤ (V : ℝ) ^ 2 := by
  calc
    (∑ v ∈ Icc 1 V, (v : ℝ) * |mobiusWeight V b v|)
      ≤ ∑ v ∈ Icc 1 V, (V : ℝ) := sum_le_sum fun v _ => mul_abs_mobiusWeight_le V b hb v
    _ = (V : ℝ) ^ 2 := by simp [Nat.card_Icc, pow_two]

end Squares
