import LottTheorems.Simplex.Geometry
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Corollary 1.2. Absorption of the logarithmic loss uses mathlib's explicit
Chebyshev lower bound. -/
namespace LottTheorems.Simplex

private theorem succ_le_three_halves_pow (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) + 1 ≤ (3/2 : ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ, Nat.cast_succ]
    have ha : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith

/-- A form of Chebyshev's lower bound that absorbs one arbitrarily small power. -/
theorem primeCounting_absorb (e : ℝ) (he : 0 < e) :
    ∃ b : ℝ, 0 < b ∧ ∀ N : ℕ, 2 ≤ N →
      b * (N:ℝ) ≤ (N.primeCounting : ℝ) * (N:ℝ)^e := by
  let a := Real.log 2 - Real.log (3/2)
  have ha : 0 < a := sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  refine ⟨min (1/4) (a*e), lt_min (by norm_num) (mul_pos ha he), ?_⟩
  intro N hN
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hπ : (0:ℝ) ≤ N.primeCounting := by positivity
  by_cases h4 : 4 ≤ N
  · have hl := Real.log_le_log (by positivity : (0:ℝ) < (N:ℝ)+1)
        (succ_le_three_halves_pow N h4)
    rw [Real.log_pow] at hl
    have hlog := (div_le_iff₀ (Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN))).mp
      (Chebyshev.pi_ge N)
    have haN : a * N ≤ (N.primeCounting : ℝ) * Real.log N := by
      dsimp [a]
      linarith
    have heN : Real.log N * e ≤ (N:ℝ)^e :=
      (le_div_iff₀ he).mp (Real.log_le_rpow_div (by positivity) he)
    calc
      _ ≤ (a*e) * N := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (a*N)*e := by ring
      _ ≤ ((N.primeCounting:ℝ)*Real.log N)*e := mul_le_mul_of_nonneg_right haN he.le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left heN hπ
  · have hn3 : (N:ℝ) ≤ 3 := by exact_mod_cast (show N ≤ 3 by omega)
    have hp : 1 ≤ N.primeCounting := by
      by_contra! hz
      have hzero : N.primeCounting = 0 := by omega
      have := Nat.primeCounting_eq_zero_iff.mp hzero
      omega
    have hp' : (1:ℝ) ≤ N.primeCounting := by exact_mod_cast hp
    calc
      _ ≤ (1/4:ℝ)*N := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ 1 := by linarith
      _ ≤ _ := one_le_mul_of_one_le_of_one_le hp' (Real.one_le_rpow h1 he.le)

/-- The prime-lattice corollary, deduced from Theorem 1.1. -/
theorem primeLattice_of_powerSaving {K d : ℕ} (hd : 0 < d) {Δ : Fin K → Point d}
    (hmain : PowerSaving Δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset (Point d),
      A ⊆ box d N → (∀ x ∈ A, ∀ j, (x j).toNat.Prime) → ¬ HasSimilarCopy Δ A →
      (A.card:ℝ) ≤ C * (N.primeCounting:ℝ)^d * (N:ℝ)^(-c) := by
  obtain ⟨C,c,hC,hc,hbound⟩ := hmain
  let e := c/(2*d)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he : 0 < e := div_pos hc (by positivity)
  obtain ⟨b,hb,hπ⟩ := primeCounting_absorb e he
  refine ⟨C/b^d, c/2, by positivity, by positivity, ?_⟩
  intro N hN A hbox hprime hfree
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  by_cases h2 : 2 ≤ N
  · have hm := hbound N hN A hbox hfree
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ b*(N:ℝ)) (hπ N h2) d
    rw [mul_pow, mul_pow] at hp
    have hpow : (N:ℝ)^((d:ℝ)-c) = (N:ℝ)^d * (N:ℝ)^(-c) := by
      rw [sub_eq_add_neg, Real.rpow_add hN', Real.rpow_natCast]
    have hex : e*(d:ℝ) + -c = -(c/2) := by
      dsimp [e]
      field_simp
      ring
    calc
      _ ≤ C * (N:ℝ)^((d:ℝ)-c) := hm
      _ = (C/b^d) * (b^d*(N:ℝ)^d) * (N:ℝ)^(-c) := by
        rw [hpow]
        field_simp
      _ ≤ (C/b^d) * ((N.primeCounting:ℝ)^d*((N:ℝ)^e)^d) * (N:ℝ)^(-c) := by
        gcongr
      _ = _ := by
        rw [← Real.rpow_natCast ((N:ℝ)^e) d, ← Real.rpow_mul hN'.le]
        rw [mul_assoc (C/b^d), mul_assoc, ← Real.rpow_add hN', hex, ← mul_assoc]
  · have hNe : N = 1 := by omega
    subst N
    have hA : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      let j : Fin d := ⟨0,hd⟩
      have hxj := mem_box.mp (hbox hx) j
      have heq : x j = 1 := by simpa using le_antisymm hxj.2 hxj.1
      have hp := hprime x hx j
      simp [heq] at hp
      exact Nat.not_prime_one hp
    simp [hA, hd.ne', Nat.primeCounting_one]

end LottTheorems.Simplex
