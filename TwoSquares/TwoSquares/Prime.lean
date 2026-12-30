import TwoSquares.Complete

/-! # Prime level: the squared Gauss sum is real with modulus p.
A change of variables using u²+v² = −1 suffices, avoiding a sign choice.
-/
noncomputable section
namespace TwoSquares.Local
open Finset
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

private theorem char_conj (x : ZMod p) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change conj (↑(ZMod.toCircle x) : ℂ) = ↑(ZMod.toCircle (-x))
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private def reflection (u v : ZMod p) (h : u^2 + v^2 = -1) :
    Equiv.Perm (ZMod p × ZMod p) where
  toFun z := (u*z.1 + v*z.2, v*z.1 - u*z.2)
  invFun z := (-(u*z.1 + v*z.2), -(v*z.1 - u*z.2))
  left_inv z := by
    ext <;> dsimp
    · linear_combination -z.1 * h
    · linear_combination -z.2 * h
  right_inv z := by
    ext <;> dsimp
    · linear_combination -z.1 * h
    · linear_combination -z.2 * h

theorem G_prime_real (a : ℕ) : (G p a ^ 2).im = 0 := by
  obtain ⟨u, v, huv⟩ := ZMod.sq_add_sq p (-1)
  let F (z : ZMod p × ZMod p) := ZMod.stdAddChar ((a : ZMod p) * (z.1^2 + z.2^2))
  have hsq : G p a^2 = ∑ z, F z := by
    rw [G_char, sq, sum_mul_sum, Fintype.sum_prod_type]
    simp only [F, mul_add, AddChar.map_add_eq_mul]
  have he : conj (G p a ^ 2) = G p a ^ 2 := by
    rw [hsq, map_sum]
    apply Fintype.sum_equiv (reflection u v huv)
    intro z
    unfold F
    rw [char_conj]
    congr 1
    simp only [reflection, Equiv.coe_fn_mk]
    linear_combination -(a : ZMod p) * (z.1^2 + z.2^2) * huv
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  linarith

private def hyperbolic (ht : (2 : ZMod p) ≠ 0) : Equiv.Perm (ZMod p × ZMod p) where
  toFun z := (z.1 + z.2, z.1 - z.2)
  invFun z := ((z.1 + z.2)/2, (z.1 - z.2)/2)
  left_inv z := by ext <;> dsimp <;> field_simp <;> ring
  right_inv z := by ext <;> dsimp <;> field_simp <;> ring

theorem G_prime_norm {a : ℕ} (ho : p ≠ 2) (ha : p.Coprime a) :
    ‖G p a ^ 2‖ = (p : ℝ) := by
  have ht : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have ha0 : (a : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime _ _).mpr ha.symm).ne_zero
  let F (z : ZMod p × ZMod p) := ZMod.stdAddChar ((a : ZMod p) * z.1 * z.2)
  have hs : G p a * conj (G p a) = ∑ z, F z := by
    rw [G_char, map_sum, sum_mul_sum]
    let L (z : ZMod p × ZMod p) :=
      ZMod.stdAddChar ((a : ZMod p)*z.1^2) * conj (ZMod.stdAddChar ((a : ZMod p)*z.2^2))
    change (∑ x, ∑ y, L (x,y)) = _
    rw [← Fintype.sum_prod_type]
    apply Fintype.sum_equiv (hyperbolic ht)
    intro z
    unfold L F
    rw [char_conj, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [hyperbolic, Equiv.coe_fn_mk]
    ring
  have hinner (x : ZMod p) :
      ∑ y : ZMod p, F (x,y) = if x = 0 then (p : ℂ) else 0 := by
    simpa [F, ha0, AddChar.mulShift_apply, ZMod.card, mul_comm, mul_assoc, mul_left_comm] using
      AddChar.sum_mulShift ((a : ZMod p)*x) (ZMod.isPrimitive_stdAddChar p)
  rw [Fintype.sum_prod_type] at hs
  simp_rw [hinner] at hs
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at hs
  have hr := congrArg Complex.re hs
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.natCast_re] at hr
  rw [norm_pow, ← Complex.normSq_eq_norm_sq, hr]

end TwoSquares.Local
