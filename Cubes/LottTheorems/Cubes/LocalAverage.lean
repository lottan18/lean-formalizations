import LottTheorems.Cubes.Local
import LottTheorems.Cubes.Vanishing

/-! # Valuation shells in the actual local cubic average

We use natural representatives in the interval from zero to the modulus minus
one, so that divisibility and the zero residue are handled by the same weight.
-/

namespace LottTheorems.Cubes
noncomputable section

/-- The phase of (9) at the residue represented by n. -/
def cubicPhase (p : ℕ) [Fact p.Prime] (m a n : ℕ) : ℂ :=
  ZMod.stdAddChar ((a : ZMod (p^m)) * (n : ZMod (p^m))^3)

/-- Equation (9), summed over the canonical representatives modulo p^m. -/
def localCubicMean (p : ℕ) [Fact p.Prime] (m a : ℕ) : ℂ :=
  (∑ n ∈ Finset.range (p^m), (localWeight p n ((m+2)/3) : ℂ) * cubicPhase p m a n) /
    (p : ℂ)^m

/-- The density (8). At each new level only the old zero residue changes.
This definition also covers the integer n = 0. -/
def geometricWeight (g : ℝ) (p n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    if p^(k+1) ∣ n then (p * g)^(k+1)
    else if p^k ∣ n then (p * (1 - g) / (p - 1)) * (p * g)^k
    else geometricWeight g p n k

theorem geometricWeight_of_dvd (g : ℝ) {p n k : ℕ} (h : p^k ∣ n) :
    geometricWeight g p n k = (p * g)^k := by
  cases k <;> simp [geometricWeight, h]

theorem geometricWeight_of_exact_power (g : ℝ) {p n j K : ℕ} (hj : j < K)
    (hlo : p^j ∣ n) (hhi : ¬p^(j+1) ∣ n) :
    geometricWeight g p n K = (p * (1 - g) / (p - 1)) * (p * g)^j := by
  induction K with
  | zero => omega
  | succ k ih =>
    have hn : ¬p^(k+1) ∣ n := fun h => hhi ((pow_dvd_pow p (by omega)).trans h)
    rcases Nat.eq_or_lt_of_le (by omega : j ≤ k) with heq | hlt
    · subst k
      simp [geometricWeight, hlo, hhi]
    · have hk : ¬p^k ∣ n := fun h => hhi ((pow_dvd_pow p (by omega)).trans h)
      simpa [geometricWeight, hn, hk] using ih hlt


private theorem geometricWeight_eq_localWeight (p n K : ℕ) :
    geometricWeight (gamma p) p n K = localWeight p n K := by
  induction K with
  | zero => rfl
  | succ k ih => simp only [geometricWeight, localWeight, ih]

/-- The modular average (9) with arbitrary real parameter g. -/
def geometricCubicMean (g : ℝ) (p : ℕ) [Fact p.Prime] (m a : ℕ) : ℂ :=
  (∑ n ∈ Finset.range (p^m), (geometricWeight g p n ((m+2)/3) : ℂ) * cubicPhase p m a n) /
    (p : ℂ)^m

private theorem geometricCubicMean_eq_localCubicMean (p : ℕ) [Fact p.Prime] (m a : ℕ) :
    geometricCubicMean (gamma p) p m a = localCubicMean p m a := by
  simp only [geometricCubicMean, localCubicMean, geometricWeight_eq_localWeight]

private theorem sum_units_repr {p : ℕ} [Fact p.Prime] (s : ℕ) (f : ℕ → ℂ) :
    (∑ u : (ZMod (p^(s+1)))ˣ, f (u : ZMod (p^(s+1))).val) =
      ∑ n ∈ (Finset.range (p^(s+1))).filter (fun n => ¬p ∣ n), f n := by
  classical
  apply Finset.sum_bij (fun (u : (ZMod (p^(s+1)))ˣ) _ => (u : ZMod (p^(s+1))).val)
  · intro u _
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out (p := p.Prime)) (Nat.succ_pos s)).mp
    simp
  · intro u _ v _ h
    apply Units.ext
    simpa using congrArg (fun n : ℕ => (n : ZMod (p^(s+1)))) h
  · intro n hn
    obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hn
    have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out (p := p.Prime))
      (Nat.succ_pos s)).mpr hcop
    exact ⟨hu.unit, Finset.mem_univ _, by
      rw [IsUnit.unit_spec, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hlt)]⟩
  · simp

private theorem sum_multiples_repr {p : ℕ} (hp : 0 < p) (s : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range (p^s), f (p*n)) =
      ∑ n ∈ (Finset.range (p^(s+1))).filter (fun n => p ∣ n), f n := by
  apply Finset.sum_bij (fun n _ => p*n)
  · intro n hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right _ _⟩
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hn) hp
  · intro n _ m _ h
    exact Nat.eq_of_mul_eq_mul_left hp h
  · intro n hn
    obtain ⟨hlt, m, hm⟩ := Finset.mem_filter.mp hn
    subst n
    refine ⟨m, Finset.mem_range.mpr ?_, rfl⟩
    have h := Finset.mem_range.mp hlt
    rw [pow_succ'] at h
    exact (Nat.mul_lt_mul_left hp).mp h
  · simp

/-- The counting measure on a prime power splits into its units and the
pushforward of counting measure modulo the preceding power by n ↦ p*n. -/
theorem sum_split_units_multiples {p : ℕ} [Fact p.Prime] (s : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range (p^(s+1)), f n) =
      (∑ u : (ZMod (p^(s+1)))ˣ, f (u : ZMod (p^(s+1))).val) +
        ∑ n ∈ Finset.range (p^s), f (p*n) := by
  rw [sum_units_repr, sum_multiples_repr (Fact.out (p := p.Prime)).pos]
  exact (Finset.sum_filter_add_sum_filter_not (Finset.range (p^(s+1))) (fun n => p ∣ n) f).symm.trans (add_comm _ _)

/-- Removing a factor p from n shifts every valuation shell down by one. -/
theorem geometricWeight_mul_prime (g : ℝ) {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    geometricWeight g p (p*n) (k+1) = (p * g) * geometricWeight g p n k := by
  have hd (j : ℕ) : p^(j+1) ∣ p*n ↔ p^j ∣ n := by
    rw [pow_succ', Nat.mul_dvd_mul_iff_left hp.pos]
  induction k with
  | zero => simp [geometricWeight]
  | succ k ih =>
    by_cases hi : p^(k+1) ∣ n
    · rw [geometricWeight_of_dvd g ((hd _).mpr hi), geometricWeight_of_dvd g hi, pow_succ' _ (k+1)]
    · by_cases hlo : p^k ∣ n
      · rw [geometricWeight_of_exact_power g (Nat.lt_succ_self (k+1)) ((hd k).mpr hlo) (by rw [hd]; exact hi),
          geometricWeight_of_exact_power g (Nat.lt_succ_self k) hlo hi, pow_succ']
        ring
      · simpa only [geometricWeight, hd, if_neg hi, if_neg hlo] using ih

private theorem geometricWeight_periodic (g : ℝ) (p K m : ℕ) (hK : K ≤ m) :
    Function.Periodic (fun n => geometricWeight g p n K) (p^m) := by
  induction K with
  | zero => simp [geometricWeight, Function.Periodic]
  | succ k ih =>
    intro n
    have h₁ : p^(k+1) ∣ n + p^m ↔ p^(k+1) ∣ n := by
      exact (Nat.dvd_add_iff_left (pow_dvd_pow p hK)).symm
    have h₀ : p^k ∣ n + p^m ↔ p^k ∣ n := by
      exact (Nat.dvd_add_iff_left (pow_dvd_pow p (by omega : k ≤ m))).symm
    simp only [geometricWeight, h₁, h₀, ih (by omega : k ≤ m) n]

private theorem sum_periods (f : ℕ → ℂ) (q t : ℕ) (h : Function.Periodic f q) :
    ∑ n ∈ Finset.range (t*q), f n = (t : ℂ) * ∑ n ∈ Finset.range q, f n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    simpa [Nat.add_comm] using h.nat_mul t n

theorem cubicPhase_mul_prime (p : ℕ) [Fact p.Prime] (m a n : ℕ) :
    cubicPhase p (m+3) a (p*n) = cubicPhase p m a n := by
  have hform (e x : ℕ) : cubicPhase p e a x =
      Complex.exp (2 * Real.pi * Complex.I * ↑(a*x^3 : ℕ) / ↑(p^e : ℕ)) := by
    unfold cubicPhase
    rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  rw [hform, hform]
  congr 1
  have hpos : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  push_cast
  rw [pow_add]
  field_simp

private theorem weighted_periodic (g : ℝ) (p : ℕ) [Fact p.Prime] (m a : ℕ) :
    Function.Periodic (fun n => (geometricWeight g p n ((m+2)/3) : ℂ) * cubicPhase p m a n) (p^m) := by
  intro n
  have hw : geometricWeight g p (n + p^m) ((m+2)/3) = geometricWeight g p n ((m+2)/3) :=
    geometricWeight_periodic g p ((m+2)/3) m (by omega) n
  dsimp only
  rw [hw]
  simp only [cubicPhase, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- The weighted sum on the unit shell has relative mass 1−γ. -/
private theorem sum_unit_shell (g : ℝ) (p : ℕ) [Fact p.Prime] (s a k : ℕ) :
    (∑ u : (ZMod (p^(s+1)))ˣ,
      (geometricWeight g p (u : ZMod (p^(s+1))).val (k+1) : ℂ) *
        cubicPhase p (s+1) a (u : ZMod (p^(s+1))).val) =
    ((p : ℂ)^(s+1) * (1-(g : ℂ))) * unitCubicMean (a : ZMod (p^(s+1))) := by
  have hp := Fact.out (p := p.Prime)
  have hw (u : (ZMod (p^(s+1)))ˣ) : geometricWeight g p (u : ZMod (p^(s+1))).val (k+1) =
      (p : ℝ)*(1-g)/(p-1) := by
    have hn : ¬p ∣ (u : ZMod (p^(s+1))).val := by
      apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos s)).mp
      simp
    simpa using geometricWeight_of_exact_power g (p := p) (j := 0) (Nat.zero_lt_succ k)
      (one_dvd (u : ZMod (p^(s+1))).val) (by simpa using hn)
  simp_rw [hw]
  simp only [cubicPhase, ZMod.natCast_zmod_val]
  rw [← Finset.mul_sum, unitCubicMean, Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub hp.one_le]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr (by exact_mod_cast hp.ne_one) : (p : ℝ)-1 ≠ 0)
  field_simp
  ring

/-- Removing the unit shell gives the exact recurrence, even for an imprimitive numerator. -/
theorem geometricCubicMean_add_three (g : ℝ) (p : ℕ) [Fact p.Prime] (m a : ℕ) :
    geometricCubicMean g p (m+3) a =
      (1-(g : ℂ)) * unitCubicMean (a : ZMod (p^(m+3))) +
        (g : ℂ) * geometricCubicMean g p m a := by
  let w (n : ℕ) : ℂ := (geometricWeight g p n ((m+2)/3) : ℂ) * cubicPhase p m a n
  have hk : (m+3+2)/3 = (m+2)/3+1 := by omega
  have hmult (n : ℕ) :
      (geometricWeight g p (p*n) ((m+2)/3+1) : ℂ) * cubicPhase p (m+3) a (p*n) =
        ((p : ℂ) * (g : ℂ)) * w n := by
    rw [geometricWeight_mul_prime g (Fact.out (p := p.Prime)), cubicPhase_mul_prime]
    push_cast
    simp only [w, mul_assoc]
  have hlifts : ∑ n ∈ Finset.range (p^(m+2)), w n =
      (p : ℂ)^2 * ∑ n ∈ Finset.range (p^m), w n := by
    rw [pow_add, Nat.mul_comm, sum_periods w _ _ (weighted_periodic g p m a)]
    push_cast
    rfl
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  unfold geometricCubicMean
  rw [hk, sum_split_units_multiples (m+2), sum_unit_shell g]
  simp_rw [hmult]
  rw [← Finset.mul_sum, hlifts]
  change (_ + _) / (p : ℂ)^(m+3) = _ + (g : ℂ) *
    ((∑ n ∈ Finset.range (p^m), w n) / (p : ℂ)^m)
  rw [pow_add]
  field_simp
  ring

/-- The first two conductors have constant phase on the nonunits. -/
theorem geometricCubicMean_initial (g : ℝ) (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : s ≤ 1) (a : ℕ) :
    geometricCubicMean g p (s+1) a =
      (g : ℂ) + (1-(g : ℂ)) * unitCubicMean (a : ZMod (p^(s+1))) := by
  have hphase (n : ℕ) : cubicPhase p (s+1) a (p*n) = 1 := by
    unfold cubicPhase
    have hpz : (p : ZMod (p^(s+1)))^3 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p (by omega)
    simp [Nat.cast_mul, mul_pow, hpz]
  have hk : (s+1+2)/3 = 0+1 := by omega
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  rw [geometricCubicMean, hk, sum_split_units_multiples s, sum_unit_shell g]
  have hw (n : ℕ) : geometricWeight g p (p*n) (0+1) = (p : ℝ) * g := by
    simpa only [geometricWeight, mul_one] using geometricWeight_mul_prime g (Fact.out (p := p.Prime)) n 0
  simp only [hw, hphase, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rw [pow_succ]
  field_simp
  ring

@[simp] theorem geometricCubicMean_zero (g : ℝ) (p : ℕ) [Fact p.Prime] (a : ℕ) :
    geometricCubicMean g p 0 a = 1 := by
  have hz : cubicPhase p 0 a 0 = 1 := by
    have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    unfold cubicPhase
    rw [Subsingleton.elim ((a : ZMod (p^0)) * ((0 : ℕ) : ZMod (p^0))^3) 0, AddChar.map_zero_eq_one]
  simp [geometricCubicMean, geometricWeight, hz]


theorem localWeight_mul_prime {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    localWeight p (p*n) (k+1) = (p * gamma p) * localWeight p n k := by
  simpa only [geometricWeight_eq_localWeight] using geometricWeight_mul_prime (gamma p) hp n k

theorem localCubicMean_add_three (p : ℕ) [Fact p.Prime] (m a : ℕ) :
    localCubicMean p (m+3) a =
      (1-(gamma p : ℂ)) * unitCubicMean (a : ZMod (p^(m+3))) +
        (gamma p : ℂ) * localCubicMean p m a := by
  simpa only [geometricCubicMean_eq_localCubicMean] using geometricCubicMean_add_three (gamma p) p m a

theorem localCubicMean_initial (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : s ≤ 1) (a : ℕ) :
    localCubicMean p (s+1) a =
      (gamma p : ℂ) + (1-(gamma p : ℂ)) * unitCubicMean (a : ZMod (p^(s+1))) := by
  simpa only [geometricCubicMean_eq_localCubicMean] using geometricCubicMean_initial (gamma p) p s hs a

@[simp] theorem localCubicMean_zero (p : ℕ) [Fact p.Prime] (a : ℕ) :
    localCubicMean p 0 a = 1 := by
  simpa only [geometricCubicMean_eq_localCubicMean] using geometricCubicMean_zero (gamma p) p a

/-- The unit mean equals its real part as a complex number. -/
private theorem ofReal_re_unitCubicMean {q : ℕ} [NeZero q] (a : ZMod q) :
    ((unitCubicMean a).re : ℂ) = unitCubicMean a :=
  Complex.ext rfl (by simp [unitCubicMean_im])

/-- Equation (13) is the shell expansion of the actual modular average (9).
No coprimality of the numerator is needed. -/
theorem localCubicMean_eq_shellWitness (p : ℕ) [Fact p.Prime] (a m : ℕ) :
    localCubicMean p m a =
      (shellWitness (gamma p) (fun s => (unitCubicMean (a : ZMod (p^s))).re) m : ℂ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | ⟨_ | ⟨_ | m⟩⟩
    · simp [shellWitness]
    · rw [localCubicMean_initial p 0 (by decide) a]
      norm_num [shellWitness, ofReal_re_unitCubicMean]
    · rw [localCubicMean_initial p 1 (by decide) a]
      norm_num [shellWitness, ofReal_re_unitCubicMean]
    · rw [localCubicMean_add_three p m a, ih m (by omega), shellWitness_add_three]
      push_cast
      rw [ofReal_re_unitCubicMean]

/-- Equation (10) for the original sum (9) at every primitive numerator. -/
theorem geometricCubicMean_recurrence (g : ℝ) (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : ¬p ∣ a) (m : ℕ) :
    geometricCubicMean g p (m+3) a = (g : ℂ) * geometricCubicMean g p m a := by
  have hp := Fact.out (p := p.Prime)
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega : 0 < m+3)).mpr ha
  have hz : unitCubicMean (a : ZMod (p^(m+3))) = 0 := by
    by_cases h3 : p = 3
    · subst p
      exact unitCubicMean_eq_zero_three (by omega) _ hu
    · exact unitCubicMean_eq_zero_of_ne_three h3 (by omega) _ hu
  simp [geometricCubicMean_add_three, hz]


theorem localCubicMean_recurrence (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : ¬p ∣ a) (m : ℕ) :
    localCubicMean p (m+3) a = (gamma p : ℂ) * localCubicMean p m a := by
  simpa only [geometricCubicMean_eq_localCubicMean] using geometricCubicMean_recurrence (gamma p) p ha m


/-- Iterating the conductor recurrence gives (14). Taking r = 0, 1 or 2
and inserting the initial values recovers all three cases of the formula. -/
theorem geometricCubicMean_blocks (g : ℝ) (p : ℕ) [Fact p.Prime] {a : ℕ}
    (ha : ¬p ∣ a) (j r : ℕ) :
    geometricCubicMean g p (3*j+r) a = (g : ℂ)^j * geometricCubicMean g p r a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 3*(j+1)+r = (3*j+r)+3 by omega, geometricCubicMean_recurrence g p ha, ih, pow_succ']
    ring

/-- Deduction of Lemma 3.2 from the prime-level inequality in Lemma 3.1. -/
theorem localCubicMean_nonneg_of_prime_bound (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : ¬p ∣ a)
    (hprime : -(1 + 2 * Real.sqrt p) / (p - 1 : ℝ) ≤ (unitCubicMean (a : ZMod p)).re)
    (m : ℕ) :
    (localCubicMean p m a).im = 0 ∧ 0 ≤ (localCubicMean p m a).re := by
  rw [localCubicMean_eq_shellWitness]
  refine ⟨rfl, ?_⟩
  change 0 ≤ shellWitness (gamma p) (fun s => (unitCubicMean (a : ZMod (p^s))).re) m
  have hp := Fact.out (p := p.Prime)
  have hu (s : ℕ) (hs : 0 < s) : IsUnit (a : ZMod (p^s)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).mpr ha
  apply shellWitness_gamma_nonneg hp
  · intro j
    have hzero : unitCubicMean (a : ZMod (p^(j+3))) = 0 := by
      by_cases h3 : p = 3
      · subst p
        exact unitCubicMean_eq_zero_three (by omega) _ (hu _ (by omega))
      · exact unitCubicMean_eq_zero_of_ne_three h3 (by omega) _ (hu _ (by omega))
    simp [hzero]
  · intro _
    exact ⟨(unitCubicMean_re_mem _).1, (unitCubicMean_re_mem _).1⟩
  · intro h3
    constructor
    · have hmean (q : ℕ) [NeZero q] (hq : q = p) :
          (unitCubicMean (a : ZMod q)).re = (unitCubicMean (a : ZMod p)).re := by
          subst q
          rfl
      exact hprime.trans_eq (hmean (p^1) (pow_one p)).symm
    · simp [unitCubicMean_eq_zero_of_ne_three h3 (by decide : 2 ≤ 2) _ (hu 2 (by decide))]

end
end LottTheorems.Cubes
