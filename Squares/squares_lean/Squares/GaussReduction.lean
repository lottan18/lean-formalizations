import Squares.GaussBounds
import Squares.DivisorRoot

/-!
# Reduction of quadratic Gauss sums to a smaller modulus

The finite-sum reduction is proved by enumerating the residues modulo `g*m`
as the pairs `(i,j)` with representative `j + m*i`.
-/

open scoped BigOperators
open Finset

namespace Squares.GaussReduction

open Squares.GaussAlgebra Squares.GaussBounds

lemma finEquiv_eq_natCast {q : ℕ} [NeZero q] (x : Fin q) :
    ZMod.finEquiv q x = (x.val : ZMod q) := by
  have hv : (ZMod.finEquiv q x).val = x.val := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => rfl
  rw [← hv, ZMod.natCast_zmod_val]

lemma character_natCast {q : ℕ} [NeZero q] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod q) = Complex.exp
      (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ)) := by
  simpa using (ZMod.stdAddChar_coe (N := q) (n : ℤ))

lemma character_common_factor (g m n : ℕ) [NeZero g] [NeZero m] :
    ZMod.stdAddChar ((g*n : ℕ) : ZMod (g*m)) =
      ZMod.stdAddChar (n : ZMod m) := by
  rw [character_natCast, character_natCast]
  congr 1
  push_cast
  have hg : (g : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne g)
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  field_simp [hg, hm]
  ring

/-- Exact reduction before normalization. -/
theorem quadraticSum_common_factor (g m a : ℕ) [NeZero g] [NeZero m] :
    quadraticSum ((g*a : ℕ) : ZMod (g*m)) =
      (g : ℂ) * quadraticSum (a : ZMod m) := by
  let e : Fin g × Fin m ≃ ZMod (g*m) :=
    finProdFinEquiv.trans (ZMod.finEquiv (g*m)).toEquiv
  have he (ij : Fin g × Fin m) :
      e ij = ((ij.2.val + m * ij.1.val : ℕ) : ZMod (g*m)) := by
    exact finEquiv_eq_natCast _
  calc
    quadraticSum ((g*a : ℕ) : ZMod (g*m)) =
        ∑ ij : Fin g × Fin m, ZMod.stdAddChar ((a * ij.2.val^2 : ℕ) : ZMod m) := by
      unfold quadraticSum
      symm
      apply Fintype.sum_equiv e
      intro ij
      rw [he]
      have h := character_common_factor g m (a * (ij.2.val + m*ij.1.val)^2)
      symm
      calc
        ZMod.stdAddChar (((g*a : ℕ) : ZMod (g*m)) *
          ((ij.2.val + m*ij.1.val : ℕ) : ZMod (g*m))^2) =
            ZMod.stdAddChar ((g * (a * (ij.2.val + m*ij.1.val)^2) : ℕ) : ZMod (g*m)) := by
              congr 1
              push_cast
              ring
        _ = ZMod.stdAddChar ((a * (ij.2.val + m*ij.1.val)^2 : ℕ) : ZMod m) := h
        _ = ZMod.stdAddChar ((a * ij.2.val^2 : ℕ) : ZMod m) := by simp
    _ = (g : ℂ) * ∑ j : Fin m, ZMod.stdAddChar ((a*j.val^2 : ℕ) : ZMod m) := by
      rw [Fintype.sum_prod_type]
      simp
    _ = (g : ℂ) * quadraticSum (a : ZMod m) := by
      congr 1
      unfold quadraticSum
      apply Fintype.sum_equiv (ZMod.finEquiv m).toEquiv
      intro j
      simp [finEquiv_eq_natCast]

/-- Cancelling a common factor from numerator and modulus preserves the mean. -/
theorem normalized_common_factor (g m a : ℕ) [NeZero g] [NeZero m] :
    quadraticSum ((g*a : ℕ) : ZMod (g*m)) / ((g*m : ℕ) : ℂ) =
      quadraticSum (a : ZMod m) / (m : ℂ) := by
  rw [quadraticSum_common_factor, Nat.cast_mul]
  have hg : (g : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne g)
  exact mul_div_mul_left _ _ hg

theorem normalized_of_factorization (q g m a : ℕ) [NeZero q] [NeZero g] [NeZero m]
    (hq : q = g*m) :
    quadraticSum ((g*a : ℕ) : ZMod q) / (q : ℂ) =
      quadraticSum (a : ZMod m) / (m : ℂ) := by
  subst q
  exact normalized_common_factor g m a

theorem normalized_divisible_coefficient (q g m a s : ℕ)
    [NeZero q] [NeZero g] [NeZero m] (hq : q = g*m) (hs : g ∣ s) :
    quadraticSum ((a*s : ℕ) : ZMod q) / (q : ℂ) =
      quadraticSum ((a*(s/g) : ℕ) : ZMod m) / (m : ℂ) := by
  have hmul : g * (a*(s/g)) = a*s := by
    rw [mul_left_comm, Nat.mul_div_cancel' hs]
  simpa only [hmul] using normalized_of_factorization q g m (a*(s/g)) hq

def reducedModulus (q v : ℕ) : ℕ := q / Nat.gcd (v^2) q

lemma reduction_gcd_pos {q : ℕ} [NeZero q] (v : ℕ) : 0 < Nat.gcd (v^2) q :=
  Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne q))

instance reducedModulus_neZero (q v : ℕ) [NeZero q] : NeZero (reducedModulus q v) := by
  apply NeZero.mk
  apply Nat.ne_of_gt
  apply Nat.div_pos
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.gcd_dvd_right _ _)
  · exact reduction_gcd_pos v

/-- The actual reduced-modulus identity in the manuscript. -/
theorem quadratic_dilation_reduction {q : ℕ} [NeZero q] (a v : ℕ) :
    quadraticSum ((a*v^2 : ℕ) : ZMod q) / (q : ℂ) =
      quadraticSum ((a * (v^2 / Nat.gcd (v^2) q) : ℕ) : ZMod (reducedModulus q v)) /
        (reducedModulus q v : ℂ) := by
  let d := Nat.gcd (v^2) q
  have hd : 0 < d := reduction_gcd_pos v
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hq : d * reducedModulus q v = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hv : d * (a * (v^2 / d)) = a*v^2 := by
    rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have h := normalized_of_factorization q d (reducedModulus q v)
    (a * (v^2 / d)) hq.symm
  simpa only [hv] using h

lemma square_quotient_factorization (v g d : ℕ) (hgv : g ∣ v) (hdg : d ∣ g^2) :
    v^2 / d = (g^2 / d) * (v/g)^2 := by
  have hv : g * (v/g) = v := Nat.mul_div_cancel' hgv
  calc
    v^2 / d = ((v/g)^2 * g^2) / d := by nth_rw 1 [← hv]; congr 1; ring
    _ = (v/g)^2 * (g^2/d) := Nat.mul_div_assoc _ hdg
    _ = (g^2/d) * (v/g)^2 := mul_comm _ _

lemma quadraticSum_coprime_square_nat {q : ℕ} [NeZero q] (a v : ℕ)
    (hv : v.Coprime q) :
    quadraticSum ((a*v^2 : ℕ) : ZMod q) = quadraticSum (a : ZMod q) := by
  simpa only [Nat.cast_mul, Nat.cast_pow] using
    quadraticSum_coprime_square (a : ZMod q) v hv

/-- The complete sum depends on the dilation only through its gcd with D(q). -/
theorem quadraticSum_gcd_D {q : ℕ} [NeZero q] (a v : ℕ) (hv : v ≠ 0) :
    quadraticSum ((a*v^2 : ℕ) : ZMod q) =
      quadraticSum ((a*(Nat.gcd v (Squares.DivisorRoot.D q))^2 : ℕ) : ZMod q) := by
  let g := Nat.gcd v (Squares.DivisorRoot.D q)
  let d := Nat.gcd (v^2) q
  let m := reducedModulus q v
  letI : NeZero d := ⟨Nat.ne_of_gt (reduction_gcd_pos v)⟩
  letI : NeZero m := reducedModulus_neZero q v
  have hq : q = d*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right (v^2) q)).symm
  have hdg : d ∣ g^2 := by
    change Nat.gcd (v^2) q ∣ (Nat.gcd v (Squares.DivisorRoot.D q))^2
    rw [Squares.DivisorRoot.gcd_square_root q v (NeZero.ne q) hv]
    exact Nat.gcd_dvd_left _ _
  have hgvm : (v/g).Coprime m :=
    Squares.DivisorRoot.quotient_coprime q v (NeZero.ne q) hv
  have hcoef : a * (v^2/d) = (a*(g^2/d)) * (v/g)^2 := by
    rw [square_quotient_factorization v g d (Nat.gcd_dvd_left _ _) hdg]
    ring
  have hn : quadraticSum ((a*v^2 : ℕ) : ZMod q) / (q : ℂ) =
      quadraticSum ((a*g^2 : ℕ) : ZMod q) / (q : ℂ) := by
    rw [normalized_divisible_coefficient q d m a (v^2) hq (Nat.gcd_dvd_left _ _),
      normalized_divisible_coefficient q d m a (g^2) hq hdg, hcoef]
    congr 1
    exact quadraticSum_coprime_square_nat (a*(g^2/d)) (v/g) hgvm
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have h := congrArg (fun z : ℂ => z * (q : ℂ)) hn
  simpa only [div_mul_cancel₀ _ hq0] using h

lemma reduced_coefficient_coprime {q : ℕ} [NeZero q] (a v : ℕ) (ha : a.Coprime q) :
    (a * (v^2 / Nat.gcd (v^2) q)).Coprime (reducedModulus q v) := by
  apply Nat.coprime_mul_iff_left.mpr
  refine ⟨ha.of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)), ?_⟩
  exact Nat.gcd_div_gcd_div_gcd_of_pos_right (Nat.pos_of_ne_zero (NeZero.ne q))

theorem dilation_normalized_norm_le {q : ℕ} [NeZero q] (a v : ℕ) (ha : a.Coprime q) :
    ‖quadraticSum ((a*v^2 : ℕ) : ZMod q) / (q : ℂ)‖ ≤
      Real.sqrt (2 / (reducedModulus q v : ℝ)) := by
  rw [quadratic_dilation_reduction]
  apply quadratic_normalized_norm_le
  simpa using (ZMod.unitOfCoprime _ (reduced_coefficient_coprime a v ha)).isUnit

/-- The exact square-root majorant used in the divisor sum. -/
theorem divisor_normalized_norm_le {q : ℕ} [NeZero q] (a r : ℕ) (ha : a.Coprime q)
    (hr : r ∣ Squares.DivisorRoot.D q) :
    ‖quadraticSum ((a*r^2 : ℕ) : ZMod q) / (q : ℂ)‖ ≤
      Real.sqrt (2 * (r : ℝ) / (Squares.DivisorRoot.D q : ℝ)) := by
  apply (dilation_normalized_norm_le a r ha).trans
  apply Real.sqrt_le_sqrt
  have hm : (0 : ℝ) < reducedModulus q r := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (reducedModulus q r))
  have hD : (0 : ℝ) < Squares.DivisorRoot.D q := by
    exact_mod_cast Nat.pos_of_ne_zero (Squares.DivisorRoot.D_ne_zero (NeZero.ne q))
  apply (div_le_div_iff₀ hm hD).mpr
  have hnat : Squares.DivisorRoot.D q ≤ r * reducedModulus q r := by
    have h := Nat.mul_le_mul_left r (Squares.DivisorRoot.D_div_le_reduced q r (NeZero.ne q) hr)
    simpa only [Nat.mul_div_cancel' hr] using h
  have hreal : (Squares.DivisorRoot.D q : ℝ) ≤ (r : ℝ) * (reducedModulus q r : ℝ) := by
    exact_mod_cast hnat
  nlinarith

end Squares.GaussReduction
