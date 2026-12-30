import GroupIntersective.Derivatives

/-! Numerical parameters for the level induction. Keeping the same loss
throughout the induction makes the derivative constants explicit. -/
noncomputable section
open Finset Real
namespace GroupIntersective.GS

def budget (α : ℝ) (s : ℕ) := 2*α*3^s

def ceiling (α : ℝ) (s d : ℕ) := budget α s ^ 2 * (2048 * loss α / d)^d

def lengthScale (α X : ℝ) := X^(1/(32 * loss α))

def order (α : ℝ) (d : ℕ) := ⌈loss α / d⌉₊

variable {α X : ℝ} {d m k : ℕ}

theorem budget_pos (ha : 0 < α) (s : ℕ) : 0 < budget α s := by
  unfold budget
  positivity

theorem order_spec (hd : 1 ≤ d) (hle : (d:ℝ) ≤ loss α / 128) :
    8 ≤ order α d ∧ loss α ≤ (d:ℝ)*order α d ∧
      (d:ℝ)*order α d ≤ (129/128)*loss α := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl : 0 < loss α := by linarith
  have hlow := (div_le_iff₀ hd').mp (Nat.le_ceil (loss α / d))
  have hhigh := (lt_div_iff₀ hd').mp
    (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity : 0 ≤ loss α / d)))
  unfold order
  refine ⟨?_,by nlinarith,by nlinarith⟩
  by_contra! h
  have u : (⌈loss α / d⌉₊:ℝ) < 8 := by exact_mod_cast h
  nlinarith

theorem scale_pow (hX : 1 ≤ X) (hl : 0 < loss α) (hk : (k:ℝ) ≤ 32*loss α) :
    lengthScale α X ^ k ≤ X := by
  rw [lengthScale,←rpow_mul_natCast (by linarith : 0 ≤ X),one_div,inv_mul_eq_div]
  conv_rhs => rw [← rpow_one X]
  exact rpow_le_rpow_of_exponent_le hX ((div_le_iff₀ (by positivity)).mpr (by linarith))

theorem scale_ge (hX : 1 ≤ X) (hl : 0 < loss α) : 1 ≤ lengthScale α X :=
  one_le_rpow hX (by positivity)

theorem ceiling_lower (s : ℕ) (hd : 1 ≤ d) (hle : (d:ℝ) ≤ loss α / 128) :
    budget α s ^ 2 ≤ ceiling α s d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ ((le_div_iff₀ hd').mpr (by linarith)))

private theorem ratio {L : ℝ} (hL : 0 < L) (r : ℕ) :
    (2048*L/r)^r ≤ 3*((2048*L/(r+1:ℝ))^r) := by
  by_cases hr : r = 0
  · simp [hr]
  have hp : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have ha : ((r+1:ℝ)/r)^r ≤ 3 := by
    have h : (r+1:ℝ)/r ≤ exp (1/r) := by
      rw [add_div,div_self hp.ne',add_comm]
      exact add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) h r).trans ?_
    rw [←exp_nat_mul,mul_one_div,div_self hp.ne']
    linarith [exp_one_lt_d9]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
  rw [←mul_pow]
  exact le_of_eq (by congr 1; field_simp)

private theorem ceiling_step (hl : 0 < loss α) (hm : 0 < m)
    (h : ((d:ℝ)+1)*m ≤ (129/128)*loss α) (s : ℕ) :
    ceiling α (s+1) d ≤ 1/(64*(m:ℝ)) * ceiling α s (d+1) := by
  have he : budget α (s+1) = 3*budget α s := by rw [budget,budget,pow_succ]; ring
  rw [ceiling,ceiling,he,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left (ratio hl d) (sq_nonneg _)).trans ?_
  rw [pow_succ]
  have hu : 27 ≤ (1/(64*(m:ℝ))) * (2048*loss α/(d+1:ℝ)) := by
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) m]
  convert mul_le_mul_of_nonneg_right hu
    (show 0 ≤ budget α s ^ 2 * (2048*loss α/(d+1:ℝ))^d by positivity) using 1 <;> ring

theorem ceiling_deriv (hl : 0 < loss α) (hm : 0 < m)
    (h : (d:ℝ)*m ≤ (129/128)*loss α) (s : ℕ) (hk : k ≤ d) :
    ceiling α (s+k) (d-k) ≤ (1/(64*(m:ℝ)))^k * ceiling α s d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : ((↑(d-(k+1)):ℝ)+1)*m ≤ (129/128)*loss α := by
      have h' : (↑(d-(k+1)):ℝ)+1 ≤ d := by exact_mod_cast (show d-(k+1)+1 ≤ d by omega)
      exact (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (m:ℝ))).trans h
    rw [←Nat.add_assoc,pow_succ',mul_assoc]
    refine (ceiling_step hl hm hu (s+k)).trans ?_
    rw [show d-(k+1)+1 = d-k by omega]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)

end GroupIntersective.GS
