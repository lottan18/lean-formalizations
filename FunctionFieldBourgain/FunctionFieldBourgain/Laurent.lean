import FunctionFieldBourgain.GapDecay
import Mathlib.RingTheory.LaurentSeries

/-! # Residue coordinates at infinity

The variable in mathlib's Laurent series is Y = t⁻¹. The paper's order
of a nonzero series is the negative of its order in Y. In particular
the coefficient of Y is the residue in the additive character.
-/
noncomputable section
namespace FunctionFieldBourgain.AtInfinity
open Polynomial Finset
open scoped Classical
variable {F : Type*} [Field F]

/-- Evaluation at t = Y⁻¹. -/
def embed : F[X] →+* LaurentSeries F :=
  eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) 1)

theorem embed_C (x : F) : embed (C x) = HahnSeries.single (0:ℤ) x := by
  simp [embed,HahnSeries.C_apply]

theorem embed_X : embed (X : F[X]) = HahnSeries.single (-1 : ℤ) 1 := by simp [embed]

theorem embed_monomial (n : ℕ) (x : F) :
    embed (monomial n x) = HahnSeries.single (-(n:ℤ)) x := by
  rw [← C_mul_X_pow_eq_monomial,map_mul,embed_C,map_pow,embed_X,
    HahnSeries.single_pow,HahnSeries.single_mul_single]
  simp

theorem embed_coeff (f : F[X]) (j : ℤ) :
    (embed f).coeff j = if j ≤ 0 then f.coeff (-j).toNat else 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,HahnSeries.coeff_add,hp,hq,Polynomial.coeff_add]
    split <;> simp
  | monomial n x =>
    rw [embed_monomial,HahnSeries.coeff_single,coeff_monomial]
    split_ifs <;> first | rfl | omega

theorem embed_at (f : F[X]) (j : ℕ) :
    (embed f).coeff (-(j:ℤ)) = f.coeff j := by simp [embed_coeff]

theorem embed_residue (f : F[X]) : (embed f).coeff 1 = 0 := by simp [embed_coeff]

theorem embed_ne {f : F[X]} (hf : f ≠ 0) : embed f ≠ 0 := by
  intro hz
  apply hf
  ext i
  rw [← embed_at,hz]
  simp

theorem coeff_first {x : LaurentSeries F} (hx : x ≠ 0) : x.coeff x.order ≠ 0 :=
  mt HahnSeries.coeff_order_eq_zero.mp hx

theorem embed_order {f : F[X]} (hf : f ≠ 0) :
    (embed f).order = -(f.natDegree:ℤ) := by
  have hu : (embed f).order ≤ -(f.natDegree:ℤ) := by
    apply HahnSeries.order_le_of_coeff_ne_zero
    rw [embed_at,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf
  apply le_antisymm hu
  by_contra! he
  apply coeff_first (embed_ne hf)
  rw [embed_coeff,if_pos (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Laurent frequencies in the residue model used by the circle method. -/
def residue (x : LaurentSeries F) : Torus F where
  toFun f := (embed f * x).coeff 1
  map_add' f g := by rw [map_add,add_mul,HahnSeries.coeff_add]
  map_smul' a f := by
    rw [smul_eq_C_mul,map_mul,embed_C,mul_assoc,HahnSeries.coeff_single_mul,sub_zero]
    rfl

theorem residue_pow (x : LaurentSeries F) (j : ℕ) :
    residue x (X^j) = x.coeff (j+1) := by
  change (embed (X^j) * x).coeff 1 = _
  rw [← monomial_one_right_eq_X_pow,embed_monomial,HahnSeries.coeff_single_mul]
  simp [add_comm]

theorem residue_mul_pow (x : LaurentSeries F) (g : F[X]) (j : ℕ) :
    residue x (g*X^j) = (embed g * x).coeff (j+1) := by
  rw [← residue_pow]
  change (embed (g * X^j) * x).coeff 1 = (embed (X^j) * (embed g * x)).coeff 1
  rw [map_mul,mul_assoc,mul_left_comm]

/-- Polynomial part in the paper's variable t. -/
def integralPart (x : LaurentSeries F) : F[X] :=
  ∑ j ∈ range ((-x.order).toNat + 1), monomial j (x.coeff (-(j:ℤ)))

theorem integralPart_coeff (x : LaurentSeries F) (j : ℕ) :
    (integralPart x).coeff j = x.coeff (-(j:ℤ)) := by
  simp only [integralPart,finsetSum_coeff,coeff_monomial,sum_ite_eq',mem_range]
  split
  · rfl
  · exact (HahnSeries.coeff_eq_zero_of_lt_order (by omega)).symm

theorem fractional_coeff (x : LaurentSeries F) {j : ℤ} (hj : j ≤ 0) :
    (x - embed (integralPart x)).coeff j = 0 := by
  rw [HahnSeries.coeff_sub,embed_coeff,if_pos hj,integralPart_coeff,
    Int.toNat_of_nonneg (by omega),neg_neg,sub_self]

theorem fractional_order {x : LaurentSeries F} (hx : x - embed (integralPart x) ≠ 0) :
    0 < (x - embed (integralPart x)).order := by
  by_contra! h
  exact coeff_first hx (fractional_coeff x h)

end FunctionFieldBourgain.AtInfinity
