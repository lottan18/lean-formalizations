import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # Common-denominator reduction for the major-arc cover -/

namespace LottTheorems.Simplex

/-- Reducing all coordinates at once preserves every fraction, and ensures that every
prime of the new common denominator has a numerator coordinate prime to it. -/
theorem exists_reduced_common_fraction {ι : Type*} (q : ℕ) (hq : 0 < q) (b : ι → ℕ) :
    ∃ q' : ℕ, 0 < q' ∧ q' ≤ q ∧ ∃ b' : ι → ℕ,
      (∀ p : q'.primeFactors, ∃ i, ¬(p : ℕ) ∣ b' i) ∧ ∀ i, b' i*q = b i*q' := by
  classical
  induction q using Nat.strong_induction_on generalizing b with
  | h q ih =>
    by_cases h : ∀ p : q.primeFactors, ∃ i, ¬(p : ℕ) ∣ b i
    · exact ⟨q, hq, le_rfl, b, h, fun _ ↦ rfl⟩
    push Not at h
    obtain ⟨p, hp⟩ := h
    have hdvd := Nat.dvd_of_mem_primeFactors p.property
    have hprime := Nat.prime_of_mem_primeFactors p.property
    let d := q / (p : ℕ)
    have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hq hdvd) hprime.pos
    have hdlt : d < q := Nat.div_lt_self hq hprime.one_lt
    obtain ⟨q', hq', hle, b', hprim, he⟩ := ih d hdlt hd (fun i ↦ b i / p)
    refine ⟨q', hq', hle.trans hdlt.le, b', hprim, fun i ↦ ?_⟩
    have hdq : d * (p : ℕ) = q := Nat.div_mul_cancel hdvd
    have hbi : b i / (p : ℕ) * p = b i := Nat.div_mul_cancel (hp i)
    calc
      b' i * q = (b' i * d) * p := by rw [Nat.mul_assoc, hdq]
      _ = (b i / p * q') * p := congrArg (· * (p : ℕ)) (he i)
      _ = (b i / p * p) * q' := by ring
      _ = b i * q' := by rw [hbi]

/-- Numerators that began in the standard residue range stay in range after reduction. -/
theorem reduced_numerator_lt {q q' b b' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (hb : b < q) (he : b'*q = b*q') : b' < q' := by
  apply (Nat.mul_lt_mul_right hq).mp
  rw [he, Nat.mul_comm q' q]
  exact Nat.mul_lt_mul_of_pos_right hb hq'

end LottTheorems.Simplex
