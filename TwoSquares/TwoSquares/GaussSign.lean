import TwoSquares.Lifting
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-! The square of the standard quadratic Gauss sum, including the sign
used in §4 of Fan and Lott. -/
noncomputable section
namespace TwoSquares.Local
open Finset

variable {p : ℕ} [Fact p.Prime]

/-- Count preimages of the squaring map and apply the quadratic character identity. -/
theorem G_prime_square {a : ℕ} (ho : p ≠ 2) (ha : p.Coprime a) :
    G p a ^ 2 = (quadraticChar (ZMod p) (-1) : ℂ) * p := by
  have ht : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have ha0 : (a : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime _ _).mpr ha.symm).ne_zero
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  let e := ZMod.stdAddChar.mulShift (a : ZMod p)
  have he : e.IsPrimitive := AddChar.IsPrimitive.of_ne_one (ZMod.isPrimitive_stdAddChar p ha0)
  have hχ : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff
    (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).mpr
      (quadraticChar_ne_one ht)
  have hz : ∑ y, e y = 0 := by
    simpa using AddChar.sum_mulShift (1 : ZMod p) he
  have hG : G p a = gaussSum χ e := by
    have hf (y : ZMod p) :
        ∑ x : ZMod p with x^2 = y, e (x^2) = χ y * e y + e y := by
      have hc : ((univ.filter (fun x : ZMod p => x^2 = y)).card : ℂ) = χ y + 1 := by
        have h := congrArg (fun n : ℤ => (n:ℂ)) (quadraticChar_card_sqrts ht y)
        change _ = (quadraticChar (ZMod p) y : ℂ) + 1
        simpa only [Set.toFinset_ofPred, Int.cast_natCast, Int.cast_add, Int.cast_one] using h
      rw [sum_congr rfl (g:=fun _ => e y) (fun x hx => congrArg e (mem_filter.mp hx).2)]
      rw [sum_const, nsmul_eq_mul, hc, add_mul, one_mul]
    rw [G_char]
    have hh := sum_fiberwise univ (fun x : ZMod p => x^2) (fun x => e (x^2))
    simp_rw [hf] at hh
    rw [sum_add_distrib, hz, add_zero] at hh
    simpa only [gaussSum, e, AddChar.mulShift_apply, mul_comm (a : ZMod p)] using hh.symm
  rw [hG, gaussSum_sq hχ ((quadraticChar_isQuadratic _).comp _) he, ZMod.card]
  rfl

def σ (p : ℕ) [Fact p.Prime] (s : ℕ) : ℤ :=
  if s % 2 = 0 then 1 else quadraticChar (ZMod p) (-1)

theorem G_odd_square {a : ℕ} (ho : p ≠ 2) (ha : p.Coprime a) (s : ℕ) :
    G (p^s) a ^ 2 = (σ p s : ℂ) * (p:ℂ)^s := by
  induction s using Nat.twoStepInduction with
  | zero => simp [σ]
  | one => simpa [σ] using G_prime_square ho ha
  | more s ih _ =>
    have hp : p.Prime := Fact.out
    have hs : σ p (s+2) = σ p s := by simp [σ]
    rw [pow_add, Nat.mul_comm (p^s), G_lift_odd hp ho (pow_pos hp.pos _) ha,
      mul_pow, ih, hs, pow_add]
    ring

end TwoSquares.Local
