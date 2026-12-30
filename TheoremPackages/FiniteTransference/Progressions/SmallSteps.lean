import Progressions.Scales
import Mathlib.Algebra.Polynomial.Inductions
open Filter Real Polynomial
noncomputable section
namespace Progressions

theorem poly_log_bound (p : Polynomial ℤ) (L : ℕ) :
    ∃ r : ℕ, ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, (y:ℝ) ≤ log n ^ L →
    |((p.eval (y:ℤ):ℤ):ℝ)| ≤ log n ^ r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    refine ⟨max r s + 1,?_⟩
    filter_upwards [hr,hs,log_large 2] with n h₁ h₂ hl
    intro y hy
    rw [eval_add,Int.cast_add,pow_succ]
    apply (abs_add_le _ _).trans
    have hl' : 1 ≤ log n := by linarith
    have ha := (h₁ y hy).trans (pow_le_pow_right₀ hl' (le_max_left r s))
    have hb := (h₂ y hy).trans (pow_le_pow_right₀ hl' (le_max_right r s))
    nlinarith [one_le_pow₀ hl' (n:=max r s)]
  | monomial j c =>
    refine ⟨1+L*j,?_⟩
    filter_upwards [log_large |(c:ℝ)|] with n hl
    intro y hy
    have h : 0 < log n := (abs_nonneg _).trans_lt hl
    simp only [← C_mul_X_pow_eq_monomial,eval_mul,eval_C,eval_pow,eval_X,
      Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_pow,Nat.abs_cast,
      pow_add,pow_one,pow_mul]
    exact mul_le_mul hl.le (pow_le_pow_left₀ (by positivity) hy _) (by positivity) h.le

theorem small_steps {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {d k : ℕ}
    {P : Family d k} (hP : Vanishes P) (L : ℕ) :
    ∀ᶠ X : ℕ in atTop, Small P (modulus a X) (stepLimit L (size a X)) (margin (size a X)) := by
  have hu : ∀ᶠ X : ℕ in atTop, ∀ j i, ∀ z : ℕ, (z:ℝ) ≤ log X ^ (4+L) →
      |(((P j i).eval (z:ℤ):ℤ):ℝ)| < margin (size a X) := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro i
    obtain ⟨r,hr⟩ := poly_log_bound (P j i) (4+L)
    filter_upwards [hr, log_margin ha ha' zero_lt_one r] with X he hh
    intro z hz
    rw [rpow_one] at hh
    exact (he z hz).trans_lt hh
  filter_upwards [hu,step_bound ha ha' L] with X hu hw
  intro y hy j i
  have he := hu j i (modulus a X * y)
    ((Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hy).2)).trans hw)
  have hs := rescale_spec (modulus a X) _ (hP j i) y
  rw [← hs,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast] at he
  have hm : (1:ℝ) ≤ modulus a X := by exact_mod_cast (primorial_pos (level a X))
  have hz := (le_mul_of_one_le_left (abs_nonneg _) hm).trans_lt he
  exact_mod_cast hz

theorem lifted_step {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (L : ℕ) :
    ∀ᶠ X : ℕ in atTop, ((modulus a X * stepLimit L (size a X):ℕ):ℝ) < log X ^ (4+L+1) := by
  filter_upwards [step_bound ha ha' L,log_large 1] with X hw hx
  rw [pow_succ]
  have : 0 < log X := by linarith
  exact hw.trans_lt (lt_mul_of_one_lt_right (by positivity) hx)

end Progressions
