/- Ported from the authors’ single-squares archive for Lean 4.33.1. See UPSTREAM.md. -/
import TwoSquares.Poisson.GaussAlgebra
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exact decomposition into residue classes

This file constructs the integer residue equivalence, proves the corresponding
absolutely convergent series identity, extracts a rational quadratic phase,
and recombines the finite residue Fourier expansion into actual Gauss sums.
-/

open scoped BigOperators
open Finset

namespace TwoSquares.Poisson.ResidueDecomposition

open TwoSquares.Poisson.GaussAlgebra

variable {q : ℕ} [NeZero q]

/-- Division with remainder, with the residue first. -/
def integerResidues (q : ℕ) [NeZero q] : ℤ ≃ ZMod q × ℤ where
  toFun n := ((n : ZMod q), n / q)
  invFun p := (q : ℤ) * p.2 + p.1.val
  left_inv n := by
    change (q : ℤ) * (n / q) + ((n : ZMod q).val : ℤ) = n
    rw [ZMod.val_intCast]
    exact Int.mul_ediv_add_emod n q
  right_inv p := by
    apply Prod.ext
    · simp
    · change ((q : ℤ) * p.2 + (p.1.val : ℤ)) / (q : ℤ) = p.2
      rw [Int.mul_add_ediv_left _ _ (by exact_mod_cast (NeZero.ne q)),
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast p.1.val_lt), add_zero]

@[simp] lemma integerResidues_symm_apply (p : ZMod q × ℤ) :
    (integerResidues q).symm p = (q : ℤ) * p.2 + p.1.val := rfl

/-- A convergent series split into its q residue classes. -/
theorem residue_tsum (f : ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ, f n) =
      ∑ r : ZMod q, ∑' k : ℤ, f ((q : ℤ)*k + r.val) := by
  have hp : Summable (fun p : ZMod q × ℤ => f ((integerResidues q).symm p)) :=
    (integerResidues q).symm.summable_iff.mpr hf
  calc
    (∑' n : ℤ, f n) = ∑' p : ZMod q × ℤ, f ((integerResidues q).symm p) :=
      ((integerResidues q).symm.tsum_eq f).symm
    _ = ∑' r : ZMod q, ∑' k : ℤ, f ((q : ℤ)*k + r.val) := hp.tsum_prod
    _ = ∑ r : ZMod q, ∑' k : ℤ, f ((q : ℤ)*k + r.val) := tsum_fintype _

lemma summable_character_mul (f : ℤ → ℂ) (hf : Summable f) (c : ℤ → ZMod q) :
    Summable (fun n => ZMod.stdAddChar (c n) * f n) := by
  apply Summable.of_norm
  simpa only [norm_mul, norm_char, one_mul] using hf.norm

/-- Extraction of the rational quadratic phase from each residue class. -/
theorem quadratic_residue_tsum (a : ZMod q) (f : ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ, ZMod.stdAddChar (a*(n : ZMod q)^2) * f n) =
      ∑ r : ZMod q, ZMod.stdAddChar (a*r^2) *
        ∑' k : ℤ, f ((q : ℤ)*k + r.val) := by
  rw [residue_tsum (q := q) _ (summable_character_mul f hf (fun n => a*(n : ZMod q)^2))]
  apply sum_congr rfl
  intro r hr
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, zero_add, ZMod.natCast_zmod_val]
  exact tsum_mul_left

/-- Recombining Fourier frequencies after applying Poisson to each residue.
The finite residue sum is exactly a quadratic Gauss sum with linear term. -/
theorem fourier_residue_exchange (a : ZMod q) (A : ℤ → ℂ) (hA : Summable A) :
    (∑ r : ZMod q, ZMod.stdAddChar (a*r^2) *
      ∑' l : ℤ, ZMod.stdAddChar ((l : ZMod q)*r) * A l) =
      ∑' l : ℤ, quadraticLinearSum a (l : ZMod q) * A l := by
  calc
    (∑ r : ZMod q, ZMod.stdAddChar (a*r^2) *
      ∑' l : ℤ, ZMod.stdAddChar ((l : ZMod q)*r) * A l) =
        ∑ r : ZMod q, ∑' l : ℤ,
          ZMod.stdAddChar (a*r^2) * (ZMod.stdAddChar ((l : ZMod q)*r) * A l) := by
      simp only [tsum_mul_left]
    _ = ∑' l : ℤ, ∑ r : ZMod q,
          ZMod.stdAddChar (a*r^2) * (ZMod.stdAddChar ((l : ZMod q)*r) * A l) := by
      symm
      apply Summable.tsum_finsetSum
      intro r hr
      exact (summable_character_mul A hA (fun l => (l : ZMod q)*r)).mul_left _
    _ = ∑' l : ℤ, quadraticLinearSum a (l : ZMod q) * A l := by
      apply tsum_congr
      intro l
      rw [quadraticLinearSum, sum_mul]
      apply sum_congr rfl
      intro r hr
      rw [← mul_assoc, ← AddChar.map_add_eq_mul]

end TwoSquares.Poisson.ResidueDecomposition
