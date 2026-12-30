import TwoSquares.Complete

/-! # Multiplicativity of the complete three-variable sum -/
noncomputable section
namespace TwoSquares.Local
open Finset

variable {m n u v : ℕ} [NeZero m] [NeZero n]

theorem crt_sum (h : m.Coprime n) (f g k : ℕ → ℂ)
    (he : ∀ x, f x = g (x%m) * k (x%n)) :
    ∑ x ∈ range (m*n), f x = (∑ y ∈ range m, g y) * (∑ z ∈ range n, k z) := by
  have hsum {q : ℕ} [NeZero q] (F : ℕ → ℂ) :
      ∑ x ∈ range q, F x = ∑ x : ZMod q, F x.val := by
    rw [← sum_range_ZMod]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hx)]
  rw [hsum f, hsum g, hsum k]
  let K (z : ZMod m × ZMod n) := g z.1.val * k z.2.val
  have ht : ∑ z, K z = (∑ y : ZMod m, g y.val) * (∑ z : ZMod n, k z.val) := by
    rw [Fintype.sum_prod_type, sum_mul_sum]
  rw [← ht]
  apply Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv
  intro x
  change f x.val = K ((ZMod.chineseRemainder h) x)
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast]
  change f x.val = g (x.val : ZMod m).val * k (x.val : ZMod n).val
  rw [ZMod.val_natCast, ZMod.val_natCast, he]

theorem crt_ψ (h : m.Coprime n) (hu : (n : ZMod m) * u = 1)
    (hv : (m : ZMod n) * v = 1) (t : ℕ) :
    ψ (m*n) t = ψ m (u*t) * ψ n (v*t) := by
  have hid : ((n*u+m*v : ℕ) : ZMod (m*n)) = 1 := by
    apply (ZMod.chineseRemainder h).injective
    rw [map_natCast, map_one]
    ext <;> simp [hu, hv]
  have he : ψ (m*n) t = ψ (m*n) (n*(u*t) + m*(v*t)) := by
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ψ_char, ψ_char, Nat.cast_mul, hid, one_mul]
  rw [he, ψ_add, ψ_scale (NeZero.pos m), Nat.mul_comm m n, ψ_scale (NeZero.pos n)]

theorem G_crt (h : m.Coprime n) (hu : (n : ZMod m) * u = 1)
    (hv : (m : ZMod n) * v = 1) (a : ℕ) :
    G (m*n) a = G m (a*u) * G n (a*v) := by
  unfold G
  apply crt_sum h
  intro x
  rw [crt_ψ h hu hv]
  simp only [ψ_char, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_mod,
    mul_assoc, mul_comm]

theorem G_modArg {q : ℕ} [NeZero q] (a x : ℕ) :
    G q (a * (x%q)^2) = G q (a * x^2) := by
  rw [G_char, G_char]
  simp only [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_mod]

theorem T_crt (h : m.Coprime n) (hu : (n : ZMod m) * u = 1)
    (hv : (m : ZMod n) * v = 1) (a : ℕ) :
    T (m*n) a = T m (a*u) * T n (a*v) := by
  unfold T
  apply crt_sum h
  intro x
  rw [G_crt h hu hv, mul_pow, G_modArg, G_modArg,
    show a*x^2*u = a*u*x^2 by ring, show a*x^2*v = a*v*x^2 by ring]

theorem C_crt (h : m.Coprime n) (hu : (n : ZMod m) * u = 1)
    (hv : (m : ZMod n) * v = 1) (a : ℕ) :
    C (m*n) a = C m (a*u) * C n (a*v) := by
  rw [C, C, C, T_crt h hu hv, Nat.cast_mul, mul_pow, div_mul_div_comm]

omit [NeZero m] in
theorem exists_inverse (h : m.Coprime n) :
    ∃ w : ℕ, (m : ZMod n) * w = 1 ∧ w.Coprime n := by
  obtain ⟨z, hz⟩ := (ZMod.isUnit_iff_coprime m n).mpr h
  refine ⟨(z⁻¹ : (ZMod n)ˣ).val.val, ?_, ?_⟩
  · rw [ZMod.natCast_zmod_val, ← hz]
    exact z.mul_inv
  · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact (z⁻¹).isUnit

end TwoSquares.Local
