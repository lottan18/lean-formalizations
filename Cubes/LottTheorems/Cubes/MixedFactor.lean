import LottTheorems.Cubes.Local
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # The local mixed factor of Lemma 3.5
The proof of (25)–(28) uses Aᵣ, the mean of the cubic phase on multiples of pʳ.
At level k+1 the Ramanujan sum is a difference of the indicators of two
successive divisibility conditions, with the factors p^(k+1) and p^k.
-/
namespace LottTheorems.Cubes
noncomputable section

/-- Aᵣ in the proof of Lemma 3.5, indexed by the multiples pʳj. -/
def multiplePhaseMean (p l r : ℕ) (phase : ℕ → ℂ) : ℂ :=
  (∑ j ∈ Finset.range (p^(l-r)), phase (p^r*j)) / (p : ℂ)^(l-r)

/-- Equation (28), allowing an arbitrary phase on the residue representatives. -/
def localMixedMean (p l k : ℕ) (phase : ℕ → ℂ) : ℂ :=
  (∑ n ∈ Finset.range (p^l), (primePowerRamanujan p n k : ℂ) * phase n) / (p : ℂ)^l

private theorem multiple_sum {p l r : ℕ} (hp : 0 < p) (hr : r ≤ l) (phase : ℕ → ℂ) :
    (∑ n ∈ (Finset.range (p^l)).filter (fun n => p^r ∣ n), phase n) =
      ∑ j ∈ Finset.range (p^(l-r)), phase (p^r*j) := by
  have hpow : p^l = p^r * p^(l-r) := by rw [← pow_add]; congr 1; omega
  symm
  apply Finset.sum_bij (fun j _ => p^r*j)
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right _ _⟩
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) (pow_pos hp _)
  · intro j _ k _ h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp _) h
  · intro n hn
    obtain ⟨h, j, rfl⟩ := Finset.mem_filter.mp hn
    refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
    have hlt := Finset.mem_range.mp h
    rw [hpow] at hlt
    exact (Nat.mul_lt_mul_left (pow_pos hp _)).mp hlt
  · simp

private theorem indicator_mean {p l r : ℕ} (hp : 0 < p) (hr : r ≤ l) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range (p^l), (if p^r ∣ n then (p : ℂ)^r else 0) * f n) / (p : ℂ)^l =
      multiplePhaseMean p l r f := by
  classical
  have hnorm : (p : ℂ)^l = (p : ℂ)^r * (p : ℂ)^(l-r) := by
    rw [← pow_add]; congr 1; omega
  have step : (∑ n ∈ Finset.range (p^l), (if p^r ∣ n then (p : ℂ)^r else 0) * f n) =
      (p : ℂ)^r * ∑ j ∈ Finset.range (p^(l-r)), f (p^r*j) := by
    rw [← multiple_sum hp hr f, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp
  rw [step, hnorm, multiplePhaseMean]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

/-- The identity L_p(k+1,m) = A_(k+1) − A_k in the proof of Lemma 3.5. -/
theorem localMixedMean_succ {p l k : ℕ} (hp : 0 < p) (hk : k+1 ≤ l) (f : ℕ → ℂ) :
    localMixedMean p l (k+1) f = multiplePhaseMean p l (k+1) f - multiplePhaseMean p l k f := by
  rw [← indicator_mean hp hk, ← indicator_mean hp (by omega : k ≤ l)]
  unfold localMixedMean
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [primePowerRamanujan, Complex.ofReal_sub, sub_mul]
  split_ifs <;> push_cast <;> ring

theorem norm_multiplePhaseMean_le_one {p : ℕ} (hp : 0 < p) (l r : ℕ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) : ‖multiplePhaseMean p l r f‖ ≤ 1 := by
  rw [multiplePhaseMean, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range (p^(l-r)), ‖f (p^r*j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (p^(l-r)), (1 : ℝ) := Finset.sum_le_sum fun _ _ => hf _
    _ = _ := by simp

/-- The bound 2 on each positive-level local factor in (26). -/
theorem norm_localMixedMean_succ_le {p l k : ℕ} (hp : 0 < p) (hk : k+1 ≤ l) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) : ‖localMixedMean p l (k+1) f‖ ≤ 2 := by
  rw [localMixedMean_succ hp hk]
  have h := norm_sub_le (multiplePhaseMean p l (k+1) f) (multiplePhaseMean p l k f)
  linarith [norm_multiplePhaseMean_le_one hp l (k+1) f hf, norm_multiplePhaseMean_le_one hp l k f hf]

/-- A multiple of pʳ has trivial cubic phase when m ≤ 3r, so Aᵣ = 1. -/
theorem multiplePhaseMean_trivial_cubic {p m r : ℕ} [Fact p.Prime] (hm : m ≤ 3*r)
    (l : ℕ) (a : ZMod (p^m)) :
    multiplePhaseMean p l r (fun n => ZMod.stdAddChar (a * (n : ZMod (p^m))^3)) = 1 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  have zeroPow : (p : ZMod (p^m))^(r*3) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow _ (by omega)
  unfold multiplePhaseMean
  simp only [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, zeroPow, zero_mul, mul_zero,
    AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_pow, div_self (pow_ne_zero _ hp0)]

/-- The local support in (25). Here the Ramanujan conductor is p^(k+1).
For k+1 > ⌈m/3⌉, both means in its difference are 1. -/
theorem localMixedMean_cubic_eq_zero {p l k m : ℕ} [Fact p.Prime] (hk : k+1 ≤ l)
    (hcut : (m+2)/3 < k+1) (a : ZMod (p^m)) :
    localMixedMean p l (k+1) (fun n => ZMod.stdAddChar (a * (n : ZMod (p^m))^3)) = 0 := by
  rw [localMixedMean_succ (Fact.out (p := p.Prime)).pos hk,
    multiplePhaseMean_trivial_cubic (by omega : m ≤ 3*(k+1)),
    multiplePhaseMean_trivial_cubic (by omega : m ≤ 3*k), sub_self]

end
end LottTheorems.Cubes
