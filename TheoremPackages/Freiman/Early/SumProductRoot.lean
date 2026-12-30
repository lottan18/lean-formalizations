import Early.SumProductBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! Clevenger, Havard, Heard, Lott, Rice and Wilson, arXiv:2307.06874v2.
The numerator part of the rational root theorem used in §§2 and 3.
We work after division by the lowest power of r. The condition
`Higher r a x` says that after clearing a power of the denominator,
x divided by r^a is an integral multiple of the numerator of r.
The argument works directly on expressions, without building the
corresponding polynomial. -/
namespace Early.SumProduct

def Higher (r : ℚ) (a : ℕ) (x : ℚ) : Prop :=
  ∃ (k : ℕ) (z : ℤ), x * (r.den:ℚ)^k = (r.num:ℚ) * z * r^a

variable {r x y : ℚ} {a b : ℕ}

theorem Higher.add (hx : Higher r a x) (hy : Higher r a y) : Higher r a (x+y) := by
  obtain ⟨k,u,hk⟩ := hx
  obtain ⟨l,v,hl⟩ := hy
  refine ⟨k+l,u*(r.den:ℤ)^l + v*(r.den:ℤ)^k,?_⟩
  push_cast
  rw [pow_add]
  linear_combination (r.den:ℚ)^l * hk + (r.den:ℚ)^k * hl

theorem Higher.sub (hx : Higher r a x) (hy : Higher r a y) : Higher r a (x-y) := by
  obtain ⟨k,u,hk⟩ := hx
  obtain ⟨l,v,hl⟩ := hy
  refine ⟨k+l,u*(r.den:ℤ)^l - v*(r.den:ℤ)^k,?_⟩
  push_cast
  rw [pow_add]
  linear_combination (r.den:ℚ)^l * hk - (r.den:ℚ)^k * hl

theorem higher_pow (r : ℚ) (h : a < b) : Higher r a (r^b) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b from h)
  refine ⟨j+1,r.num^j,?_⟩
  rw [show b = a+(j+1) by omega,pow_add]
  push_cast
  calc
    _ = (r*(r.den:ℚ))^(j+1)*r^a := by rw [mul_pow]; ring
    _ = _ := by rw [r.mul_den_eq_num,pow_succ]; ring

theorem Higher.divides {m : ℤ} (h : Higher r a ((m:ℚ)*r^a)) (hr : r ≠ 0) :
    r.num.natAbs ∣ m.natAbs := by
  obtain ⟨k,z,hz⟩ := h
  have he : (m:ℚ)*(r.den:ℚ)^k = (r.num:ℚ)*z := by
    apply mul_right_cancel₀ (pow_ne_zero a hr)
    rw [←hz]; ring
  have hd : r.num ∣ m*(r.den:ℤ)^k := ⟨z,by exact_mod_cast he⟩
  have h' := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h'
  exact (r.reduced.pow_right k).dvd_of_dvd_mul_right h'

theorem num_big (hr : 1 < r) : 1 < r.num.natAbs ∧ (r ≠ 2 → 2 < r.num.natAbs) := by
  have hu : (r.den:ℚ) < (r.num:ℚ) := by
    have := mul_lt_mul_of_pos_right hr (by exact_mod_cast r.den_pos : 0 < (r.den:ℚ))
    simpa [r.mul_den_eq_num] using this
  have hl : (r.den:ℤ) < r.num := by exact_mod_cast hu
  have hd := r.den_pos
  refine ⟨by omega,fun hne => ?_⟩
  by_contra hn
  have he : r.num = 2 := by omega
  have hd' : r.den = 1 := by omega
  apply hne
  calc
    r = _ := r.num_div_den.symm
    _ = 2 := by rw [he,hd']; norm_num

theorem no_one (hr : 1 < r) (h : Higher r a (r^a)) : False := by
  have ht : Higher r a (((1:ℤ):ℚ)*r^a) := by simpa using h
  have hu := Nat.le_of_dvd (by decide) (ht.divides (by linarith))
  exact (num_big hr).1.not_ge hu

theorem no_two (hr : 1 < r) (hn : r ≠ 2) (h : Higher r a (2*r^a)) : False := by
  have ht : Higher r a (((2:ℤ):ℚ)*r^a) := by simpa using h
  have hu := Nat.le_of_dvd (by decide) (ht.divides (by linarith))
  exact ((num_big hr).2 hn).not_ge hu

end Early.SumProduct
