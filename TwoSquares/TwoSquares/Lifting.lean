import TwoSquares.Complete

/-! # Two-step lifting for both complete sums -/
noncomputable section
namespace TwoSquares.Local
open Finset

theorem G_shift {q : ℕ} (hq : 0 < q) (a t : ℕ) :
    ∑ x ∈ range q, ψ q (a * (x+t)^2) = G q a := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [G_char]
  have hs := Equiv.sum_comp (Equiv.addRight (t : ZMod q))
    (fun x ↦ ZMod.stdAddChar ((a : ZMod q) * x^2))
  rw [← sum_range_ZMod] at hs
  simpa [ψ_char] using hs

/-- The same averaging argument works at odd p and at 2, with a
different translation in the latter case. -/
theorem G_lift {p m a D r : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hD : p^2*m ∣ D^2) (hcross : 2*D = p*m*r) (ha : p.Coprime (a*r)) :
    G (p^2*m) a = p * G m a := by
  have : NeZero p := ⟨hp.ne'⟩
  have hq : 0 < p^2*m := by positivity
  have hshift (x j : ℕ) :
      ψ (p^2*m) (a*(x+D*j)^2) =
        ψ (p^2*m) (a*x^2) * ψ p (a*r*x*j) := by
    obtain ⟨k, hk⟩ := hD
    have he : a*(x+D*j)^2 = a*x^2 + (p*m)*(a*r*x*j) + p^2*m*(a*k*j^2) := by
      linear_combination (a*x*j)*hcross + (a*j^2)*hk
    rw [he, ψ_periodic hq, ψ_add]
    congr 1
    conv_lhs => arg 1; rw [show p^2*m = (p*m)*p by ring]
    exact ψ_scale (by positivity) _
  have hf (x : ℕ) : ∑ j ∈ range p, ψ (p^2*m) (a*(x+D*j)^2) =
      (p : ℂ) * (if p ∣ x then ψ (p^2*m) (a*x^2) else 0) := by
    simp_rw [hshift x, ← mul_sum, ψ_orth]
    have hi : p ∣ a*r*x ↔ p ∣ x :=
      ⟨ha.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h _⟩
    simp only [hi]
    split <;> ring
  have hred : G (p^2*m) a =
      ∑ x ∈ range (p^2*m), if p ∣ x then ψ (p^2*m) (a*x^2) else 0 := by
    apply mul_left_cancel₀ (by exact_mod_cast hp.ne' : (p : ℂ) ≠ 0)
    rw [mul_sum, ← sum_congr rfl (fun x _ ↦ hf x), sum_comm]
    simp [G_shift hq]
  rw [hred]
  conv_lhs => arg 1; arg 1; rw [show p^2*m = p*(m*p) by ring]
  rw [sum_multiple hp]
  have hsmall (y : ℕ) : ψ (p^2*m) (a*(p*y)^2) = ψ m (a*y^2) := by
    rw [show a*(p*y)^2 = p^2*(a*y^2) by ring, ψ_scale (by positivity)]
  simp_rw [hsmall]
  apply sum_blocks
  intro x y
  rw [show a*(x+m*y)^2 = a*x^2 + m*(2*a*x*y + a*m*y^2) by ring, ψ_periodic hm]

theorem G_lift_odd {p m a : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2)
    (hm : 0 < m) (ha : p.Coprime a) :
    G (p^2*m) a = p * G m a :=
  G_lift (D := p*m) (r := 2) hp.pos hm ⟨m, by ring⟩ (by ring)
    (ha.mul_right (Nat.coprime_two_right.mpr (hp.odd_of_ne_two ho)))

theorem G_lift_two {m a : ℕ} (hm : 0 < m) (ha : Nat.Coprime 2 a) :
    G (2^2*(4*m)) a = 2 * G (4*m) a := by
  simpa using G_lift (p := 2) (m := 4*m) (a := a) (D := 4*m) (r := 1)
    (by norm_num) (by positivity) ⟨m, by ring⟩ (by ring) (by rw [mul_one]; exact ha)

theorem T_lift {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (a : ℕ)
    (hu : ∀ v : ℕ, ¬ p ∣ v → v.Coprime (p^2*m)) :
    T (p^2*m) a = ((p : ℂ)^2*m - p*m) * G (p^2*m) a ^ 2 + p^5 * T m a := by
  have : NeZero (p^2*m) := ⟨by positivity⟩
  let q := p^2*m
  let f (v : ℕ) := G q (a*v^2)^2 - G q a^2
  have hrest : T q a - (q : ℂ)*G q a^2 = ∑ v ∈ range q, if p ∣ v then f v else 0 := by
    have he (v : ℕ) : (if p ∣ v then f v else 0) = f v := by
      split
      · rfl
      · unfold f q
        rw [G_unit_square _ _ (hu v (by assumption)), sub_self]
    simp_rw [he]
    simp [f, sum_sub_distrib, T]
  have hred (y : ℕ) : f (p*y) = (p : ℂ)^4 * G m (a*y^2)^2 - G q a^2 := by
    unfold f q
    rw [show a*(p*y)^2 = p^2*(a*y^2) by ring, G_scale hm (by positivity)]
    push_cast
    ring
  have hb : ∑ y ∈ range (m*p), G m (a*y^2)^2 = (p : ℂ) * T m a := by
    apply sum_blocks
    intro x y
    rw [show a*(x+m*y)^2 = a*x^2 + m*(2*a*x*y + a*m*y^2) by ring, G_periodic hm]
  have hs : ∑ v ∈ range q, (if p ∣ v then f v else 0) =
      (p : ℂ)^4 * (p * T m a) - ((m*p : ℕ) : ℂ)*G q a^2 := by
    rw [show q = p*(m*p) by unfold q; ring, sum_multiple hp]
    simp_rw [hred]
    rw [sum_sub_distrib, ← mul_sum, hb]
    simp [q, show p*(m*p) = p^2*m by ring]
  rw [hs] at hrest
  unfold q at hrest
  push_cast at hrest
  linear_combination hrest

end TwoSquares.Local
