import FunctionFieldSarkozy.HeadPhase

/-! The finite character calculation underlying the bound quoted in
Pollack's proof of Lemma 5. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset Real
open scoped Classical ComplexConjugate
noncomputable section

variable {G P : Type*} [AddCommGroup G] [Fintype G] [Fintype P]

def hat (F : G → ℂ) (ν : AddChar G ℂ) := ∑ x, F x * ν (-x)

theorem hat_invert (F : G → ℂ) (x : G) :
    ∑ ν, hat F ν * ν x = (Fintype.card G:ℂ) * F x := by
  simp only [hat,sum_mul,mul_assoc,← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum,AddChar.sum_apply_eq_ite,neg_add_eq_zero,mul_ite,mul_zero]
  simp [mul_comm,eq_comm]

theorem hat_parseval (F : G → ℂ) (h : ∀ x, ‖F x‖ = 1) :
    ∑ ν, ‖hat F ν‖^2 = (Fintype.card G:ℝ)^2 := by
  have aux (ν) :
      ((‖hat F ν‖^2:ℝ):ℂ) = ∑ x, (hat F ν * ν x) * conj (F x) := by
    rw [Complex.sq_norm,← Complex.mul_conj]
    unfold hat
    rw [map_sum,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_mul (starRingEnd ℂ),← AddChar.map_neg_eq_conj,neg_neg]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp only [aux]
  rw [sum_comm]
  simp only [← sum_mul,hat_invert]
  simp only [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  simp [sq]

theorem hat_cost (F : G → ℂ) (h : ∀ x, ‖F x‖ = 1) :
    ∑ ν, ‖hat F ν‖ ≤ Fintype.card G * Real.sqrt (Fintype.card G:ℝ) := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : AddChar G ℂ => (1:ℝ))
    (fun ν => ‖hat F ν‖)
  simp only [one_mul,one_pow,sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul,mul_one,
    hat_parseval F h] at he
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  exact he

theorem fourier_transfer (F : G → ℂ) (h : ∀ x, ‖F x‖ = 1) (t : P → G)
    {m : ℂ} (hm : ∑ x, F x = (Fintype.card G:ℂ)*m)
    {B : ℝ} (hb : 0 ≤ B) (ht : ∀ ν : AddChar G ℂ, ν ≠ 1 → ‖∑ p, ν (t p)‖ ≤ B) :
    ‖(∑ p, F (t p)) - m * Fintype.card P‖ ≤ Real.sqrt (Fintype.card G:ℝ) * B := by
  let H := fun ν : AddChar G ℂ => hat F ν * ∑ p, ν (t p)
  have hi : ∑ ν, H ν = (Fintype.card G:ℂ) * ∑ p, F (t p) := by
    simp only [H,mul_sum]
    rw [sum_comm]
    simp only [hat_invert]
  have hp : H 1 = (Fintype.card G:ℂ)*m*Fintype.card P := by
    simp [H,hat,hm]
  have he : ∑ ν, (if ν = 1 then 0 else H ν) =
      (Fintype.card G:ℂ) * ((∑ p, F (t p)) - m * Fintype.card P) := by
    rw [mul_sub,← hi,← mul_assoc,← hp]
    have h1 : H 1 = ∑ ν, if ν = 1 then H ν else 0 := by simp
    conv_rhs => rhs; rw [h1]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ν _ => ?_
    by_cases hν : ν = 1 <;> simp [hν]
  have hh (ν : AddChar G ℂ) :
      ‖if ν = 1 then 0 else H ν‖ ≤ ‖hat F ν‖*B := by
    split
    · rw [norm_zero]; positivity
    next hν =>
      unfold H
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ht ν hν) (norm_nonneg _)
  have hc := norm_sum_le_of_le univ (fun ν _ => hh ν)
  rw [he,norm_mul,Complex.norm_natCast,← sum_mul] at hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G by positivity)
  rw [← mul_assoc]
  exact hc.trans (mul_le_mul_of_nonneg_right (hat_cost F h) hb)

end
end FunctionFieldSarkozy.Paper.Hayes
