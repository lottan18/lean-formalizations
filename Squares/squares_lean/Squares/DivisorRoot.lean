import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! The integer D(q) and the prime-exponent identities in the Gauss reduction. -/

namespace Squares.DivisorRoot

def D (q : ℕ) : ℕ := Nat.ceilRoot 2 q

theorem D_ne_zero {q : ℕ} (hq : q ≠ 0) : D q ≠ 0 :=
  Nat.ceilRoot_ne_zero.mpr ⟨by norm_num, hq⟩

theorem dvd_D_sq (q : ℕ) : q ∣ (D q)^2 :=
  Nat.dvd_ceilRoot_pow (by norm_num)

theorem D_dvd (q : ℕ) : D q ∣ q :=
  (Nat.dvd_pow_iff_ceilRoot_dvd (by norm_num : 2 ≠ 0)).mp (dvd_pow_self q (by norm_num))

theorem D_factorization (q p : ℕ) : (D q).factorization p = (q.factorization p + 1) / 2 := by
  simp only [D, Nat.factorization_ceilRoot, Finsupp.ceilDiv_apply, Nat.ceilDiv_eq_add_pred_div]
  omega

theorem gcd_nonzero_right {a b : ℕ} (hb : b ≠ 0) : a.gcd b ≠ 0 := by
  intro h
  exact hb (Nat.gcd_eq_zero_iff.mp h).2

theorem gcd_square_root (q v : ℕ) (hq : q ≠ 0) (hv : v ≠ 0) :
    Nat.gcd (v^2) q = Nat.gcd ((Nat.gcd v (D q))^2) q := by
  apply Nat.factorization_inj (gcd_nonzero_right hq) (gcd_nonzero_right hq)
  ext p
  rw [Nat.factorization_gcd (pow_ne_zero _ hv) hq,
    Nat.factorization_gcd (pow_ne_zero _ (gcd_nonzero_right (D_ne_zero hq))) hq]
  simp only [Finsupp.inf_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  rw [Nat.factorization_gcd hv (D_ne_zero hq)]
  simp only [Finsupp.inf_apply, D_factorization]
  omega

theorem reduced_modulus_ne_zero (q v : ℕ) (hq : q ≠ 0) : q / Nat.gcd (v^2) q ≠ 0 := by
  exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.gcd_dvd_right _ _))
    (Nat.pos_of_ne_zero (gcd_nonzero_right hq)))

/-- The reduced dilation is invertible modulo the reduced modulus. -/
theorem quotient_coprime (q v : ℕ) (hq : q ≠ 0) (hv : v ≠ 0) :
    Nat.Coprime (v / Nat.gcd v (D q)) (q / Nat.gcd (v^2) q) := by
  have hg : Nat.gcd v (D q) ≠ 0 := gcd_nonzero_right (D_ne_zero hq)
  have hvq : v / Nat.gcd v (D q) ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) (Nat.gcd_dvd_left _ _))
      (Nat.pos_of_ne_zero hg))
  have hqq := reduced_modulus_ne_zero q v hq
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.factorization_inj (gcd_nonzero_right hqq) (by norm_num)
  ext p
  rw [Nat.factorization_gcd hvq hqq]
  simp only [Finsupp.inf_apply, Nat.factorization_one, Finsupp.zero_apply]
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_div (Nat.gcd_dvd_right _ _)]
  simp only [Finsupp.tsub_apply]
  rw [Nat.factorization_gcd hv (D_ne_zero hq), Nat.factorization_gcd (pow_ne_zero _ hv) hq]
  simp only [Finsupp.inf_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    D_factorization]
  omega

/-- Removing a divisor of D removes precisely that divisor from the square
divisor root of the reduced modulus. -/
theorem D_reduced (q r : ℕ) (hq : q ≠ 0) (hr : r ∣ D q) :
    D (q / Nat.gcd (r^2) q) = D q / r := by
  have hr0 : r ≠ 0 := by
    intro h
    subst r
    exact D_ne_zero hq (Nat.zero_dvd.mp hr)
  have hdr : D q / r ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (D_ne_zero hq)) hr)
      (Nat.pos_of_ne_zero hr0))
  apply Nat.factorization_inj (D_ne_zero (reduced_modulus_ne_zero q r hq)) hdr
  ext p
  rw [D_factorization, Nat.factorization_div (Nat.gcd_dvd_right _ _),
    Nat.factorization_div hr]
  simp only [Finsupp.tsub_apply]
  rw [Nat.factorization_gcd (pow_ne_zero _ hr0) hq]
  simp only [Finsupp.inf_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    D_factorization]
  have hfac := (Nat.factorization_le_iff_dvd hr0 (D_ne_zero hq)).mpr hr p
  rw [D_factorization] at hfac
  omega

theorem D_div_le_reduced (q r : ℕ) (hq : q ≠ 0) (hr : r ∣ D q) :
    D q / r ≤ q / Nat.gcd (r^2) q := by
  rw [← D_reduced q r hq hr]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (reduced_modulus_ne_zero q r hq)) (D_dvd _)

end Squares.DivisorRoot
