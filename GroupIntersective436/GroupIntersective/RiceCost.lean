import GroupIntersective.RiceTaylor

/-! # Accounting for powers of p in the residue-class induction -/
noncomputable section
open Real
namespace GroupIntersective.Rice
variable {p k n t v : ℕ}

def cost (p k n t : ℕ) : ℝ :=
  k*((p^n:ℕ):ℝ) * (p:ℝ)^(((t:ℝ)+2*factOrd p k-n)/k)

theorem cost_nonneg (p k n t : ℕ) : 0 ≤ cost p k n t := by
  unfold cost
  positivity

theorem cost_trivial (hp : p.Prime) (hk : 2 ≤ k) (ht : n ≤ t + 2*factOrd p k) :
    ((p^n:ℕ):ℝ) ≤ cost p k n t := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have h : (n:ℝ) ≤ t + 2*(factOrd p k:ℝ) := by exact_mod_cast ht
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  unfold cost
  apply le_trans (le_mul_of_one_le_left (by positivity) hk1)
  apply le_mul_of_one_le_right (by positivity)
  exact one_le_rpow h1 (div_nonneg (sub_nonneg.mpr h) (by positivity))

theorem cost_prime (hp : p.Prime) (hk : 2 ≤ k) (t : ℕ) :
    ((p^(t+1):ℕ):ℝ)*((k:ℝ)*Real.sqrt p) ≤ (p:ℝ)*cost p k (t+1) t := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0:ℝ) < p := by linarith
  unfold cost
  rw [mul_left_comm (p:ℝ)]
  have hg : Real.sqrt p ≤ (p:ℝ)*(p:ℝ)^(((t:ℝ)+2*factOrd p k-((t+1:ℕ):ℝ))/k) := by
    rw [sqrt_eq_rpow,show ∀ z : ℝ, (p:ℝ)*(p:ℝ)^z = (p:ℝ)^(1+z) from
      fun z => by rw [rpow_add hp0,rpow_one]]
    apply rpow_le_rpow_of_exponent_le hp1
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) (factOrd p k)]
  rw [← mul_assoc,mul_comm _ (k:ℝ)]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

theorem cost_next (hp : p.Prime) (hk : 2 ≤ k) (hv : v+1 ≤ k) (n t : ℕ) :
    cost p k n (t+1+v) ≤ (p:ℝ)*cost p k n t := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0:ℝ) < p := by linarith
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hv' : (v:ℝ)+1 ≤ k := by exact_mod_cast hv
  unfold cost
  rw [mul_left_comm (p:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show ∀ z : ℝ, (p:ℝ)*(p:ℝ)^z = (p:ℝ)^(1+z) from
    fun z => by rw [rpow_add hp0,rpow_one]]
  apply rpow_le_rpow_of_exponent_le hp1
  push_cast
  field_simp
  linarith

theorem cost_bound (hp : p.Prime) (hk : 2 ≤ k) (n t : ℕ) :
    cost p k n t ≤ (k:ℝ)*((p^(t+factOrd p k):ℕ):ℝ) *
      ((p^n:ℕ):ℝ)^(1 - 1/(k:ℝ)) := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0:ℝ) < p := by linarith
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  unfold cost
  rw [mul_assoc,mul_assoc (k:ℝ),Nat.cast_pow,Nat.cast_pow,← rpow_natCast (p:ℝ) n,
    ← rpow_natCast (p:ℝ) (t+factOrd p k),← rpow_mul hp0.le,← rpow_add hp0,← rpow_add hp0]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply rpow_le_rpow_of_exponent_le hp1
  push_cast
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ (t:ℝ) by positivity) (show 0 ≤ (k:ℝ) - 1 by linarith),
    mul_nonneg (show 0 ≤ (factOrd p k:ℝ) by positivity) (sub_nonneg.mpr hk2)]

end GroupIntersective.Rice
