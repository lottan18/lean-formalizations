import TwoSquares.Statements

/-!
# Complete sums for the three-variable phase
The notation T denotes the unnormalized sum q³ C_q(a). Natural representatives
are convenient for reducing a divisible coefficient to a smaller modulus.
-/
noncomputable section
namespace TwoSquares.Local
open Finset

def ψ (q t : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t / (q : ℂ))

def G (q a : ℕ) : ℂ := ∑ x ∈ range q, ψ q (a * x^2)

def T (q a : ℕ) : ℂ := ∑ v ∈ range q, G q (a * v^2)^2

def C (q a : ℕ) : ℂ := T q a / (q : ℂ)^3

theorem ψ_char {q : ℕ} [NeZero q] (t : ℕ) :
    ψ q t = ZMod.stdAddChar (t : ZMod q) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ψ]

@[simp] theorem ψ_zero (q : ℕ) : ψ q 0 = 1 := by simp [ψ]

theorem ψ_add (q x y : ℕ) : ψ q (x+y) = ψ q x * ψ q y := by
  simp only [ψ, Nat.cast_add, mul_add, add_div, Complex.exp_add]

theorem ψ_multiple {q : ℕ} (hq : 0 < q) (t : ℕ) : ψ q (q*t) = 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  simp [ψ_char]

theorem ψ_scale {r q : ℕ} (hr : 0 < r) (t : ℕ) : ψ (r*q) (r*t) = ψ q t := by
  simp only [ψ, Nat.cast_mul]
  congr 1
  rw [← mul_assoc, mul_comm _ (r : ℂ), mul_assoc,
    mul_div_mul_left _ _ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0)]

theorem C_formula (q a : ℕ) :
    C q a = (∑ v ∈ range q, ∑ x ∈ range q, ∑ y ∈ range q,
      ψ q (a * v^2 * (x^2 + y^2))) / (q : ℂ)^3 := by
  simp only [C, T, G, pow_two, sum_mul_sum, mul_add, ψ_add]

theorem sum_range_ZMod {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ x ∈ range q, f x = ∑ x : ZMod q, f x := by
  refine sum_bij (fun x _ ↦ (x : ZMod q)) (fun _ _ ↦ mem_univ _)
    (fun x hx y hy he ↦ ?_) (fun x _ ↦ ⟨x.val, mem_range.mpr x.val_lt, by simp⟩)
    (fun x _ ↦ rfl)
  simpa only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_range.mp hx),
    Nat.mod_eq_of_lt (mem_range.mp hy)] using he

theorem G_char {q : ℕ} [NeZero q] (a : ℕ) :
    G q a = ∑ x : ZMod q, ZMod.stdAddChar ((a : ZMod q) * x^2) := by
  rw [← sum_range_ZMod]
  simp [G, ψ_char]

theorem G_unit_square {q : ℕ} [NeZero q] (a v : ℕ) (hv : v.Coprime q) :
    G q (a * v^2) = G q a := by
  have hu (u : (ZMod q)ˣ) :
      (∑ x : ZMod q, ZMod.stdAddChar ((a : ZMod q) * (u : ZMod q)^2 * x^2)) =
        ∑ x : ZMod q, ZMod.stdAddChar ((a : ZMod q) * x^2) := by
    apply Fintype.sum_equiv u.mulLeft
    intro x
    congr 1
    change (a : ZMod q) * (u : ZMod q)^2 * x^2 = (a : ZMod q) * ((u : ZMod q)*x)^2
    ring
  obtain ⟨u, hv'⟩ := (ZMod.isUnit_iff_coprime v q).mpr hv
  rw [G_char, G_char, Nat.cast_mul, Nat.cast_pow, ← hv']
  exact hu u

theorem ψ_orth {p : ℕ} [NeZero p] (t : ℕ) :
    ∑ j ∈ range p, ψ p (t*j) = if p ∣ t then (p : ℂ) else 0 := by
  have he := AddChar.sum_mulShift (t : ZMod p) (ZMod.isPrimitive_stdAddChar p)
  rw [← sum_range_ZMod] at he
  simpa only [ψ_char, Nat.cast_mul, AddChar.mulShift_apply, ZMod.card,
    ZMod.natCast_eq_zero_iff, Nat.cast_ite, Nat.cast_zero, mul_comm] using he

theorem sum_multiple {p : ℕ} (hp : 0 < p) (m : ℕ) (f : ℕ → ℂ) :
    ∑ x ∈ range (p*m), (if p ∣ x then f x else 0) = ∑ y ∈ range m, f (p*y) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun y _ ↦ p*y) (fun y hy ↦ ?_) (fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hp he)
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hy) hp),
       dvd_mul_right _ _⟩
  · obtain ⟨hx, y, rfl⟩ := mem_filter.mp hx
    exact ⟨y, mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp hx)), rfl⟩

theorem sum_blocks (m k : ℕ) (f : ℕ → ℂ) (hf : ∀ x y, f (x + m*y) = f x) :
    ∑ x ∈ range (m*k), f x = k * ∑ x ∈ range m, f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    exact sum_congr rfl fun x _ ↦ (congrArg f (Nat.add_comm _ _)).trans (hf x k)

theorem ψ_periodic {q : ℕ} (h : 0 < q) (x y : ℕ) :
    ψ q (x + q*y) = ψ q x := by rw [ψ_add, ψ_multiple h, mul_one]

theorem G_periodic {q : ℕ} (h : 0 < q) (x y : ℕ) :
    G q (x + q*y) = G q x := by
  unfold G
  refine sum_congr rfl fun z _ ↦ ?_
  rw [add_mul, mul_assoc q, ψ_periodic h]

theorem G_scale {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (a : ℕ) :
    G (r*q) (r*a) = r * G q a := by
  unfold G
  simp_rw [mul_assoc r a, ψ_scale hr]
  rw [Nat.mul_comm r q]
  apply sum_blocks
  intro x y
  exact (congrArg (ψ q) (show a * (x + q*y)^2 = a*x^2 + q*(2*a*x*y + a*q*y^2) by ring)).trans
    (ψ_periodic hq _ _)

@[simp] theorem G_one (a : ℕ) : G 1 a = 1 := by simp [G]
@[simp] theorem T_one (a : ℕ) : T 1 a = 1 := by simp [T]

end TwoSquares.Local
