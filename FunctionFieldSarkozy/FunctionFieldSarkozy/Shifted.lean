import FunctionFieldSarkozy.Extraction

/-!
§9.1, specialized to the two shifts 1 and -1.  For a single prime in the
congruence modulus d, orthogonality turns the primitive sum into the product
of two Ramanujan sums.  The gcd factors jump at distinct residues because
the residue characteristic is odd.
-/
namespace FunctionFieldSarkozy.Paper.Tail
open Polynomial Finset
open scoped Classical
noncomputable section

variable {A : Type*} [CommRing A] [Fintype A]

def same (χ ψ : AddChar A ℂ) := χ = 1 ↔ ψ = 1

def S (ψ : AddChar A ℂ) (x : A) : ℂ := ∑ χ, if same χ ψ then χ x else 0

theorem S_eq (ψ : AddChar A ℂ) (x : A) :
    S ψ x = if ψ = 1 then 1 else (if x = 0 then (Fintype.card A:ℂ) else 0)-1 := by
  by_cases h : ψ = 1
  · simp [S,same,h]
  rw [if_neg h,← AddChar.sum_apply_eq_ite x,eq_sub_iff_add_eq]
  have he : (1:ℂ) = ∑ χ : AddChar A ℂ, if χ = 1 then χ x else 0 := by simp
  unfold S
  conv_lhs => rhs; rw [he]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun χ _ => by by_cases hc : χ = 1 <;> simp [same,h,hc]

theorem norm_S (ψ : AddChar A ℂ) (x : A) :
    ‖S ψ x‖ ≤ if x = 0 then (Fintype.card A:ℝ) else 1 := by
  have h : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [S_eq]
  by_cases hx : x = 0 <;> by_cases hψ : ψ = 1 <;> simp [hx,hψ]
  all_goals try exact Fintype.card_pos
  all_goals
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith

def pairTerm (a b χ θ : AddChar A ℂ) :=
  if same χ a ∧ same θ b then χ 1 * θ (-1) else 0

def constrained (a b ρ : AddChar A ℂ) :=
  ∑ χ, ∑ θ, if χ * θ = ρ then pairTerm a b χ θ else 0

theorem pair_fourier (a b ρ : AddChar A ℂ) :
    (Fintype.card A:ℂ) * constrained a b ρ =
      ∑ x, ρ (-x) * (S a (x+1) * S b (x-1)) := by
  have h (χ θ : AddChar A ℂ) :
      (Fintype.card A:ℂ) * (if χ*θ = ρ then pairTerm a b χ θ else 0) =
        ∑ x, (χ*θ*ρ⁻¹) x * pairTerm a b χ θ := by
    rw [← sum_mul]
    split
    next he => rw [AddChar.sum_eq_card_of_eq_one (mul_inv_eq_one.mpr he)]
    next he => rw [AddChar.sum_eq_zero_of_ne_one (mt mul_inv_eq_one.mp he),zero_mul,mul_zero]
  simp only [constrained,mul_sum,h]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  unfold S
  rw [Finset.sum_mul_sum]
  simp only [mul_sum]
  apply sum_congr rfl
  intro χ _
  apply sum_congr rfl
  intro θ _
  simp only [AddChar.mul_apply,AddChar.inv_apply,sub_eq_add_neg,AddChar.map_add_eq_mul,pairTerm]
  by_cases h1 : same χ a <;> by_cases h2 : same θ b <;> simp [h1,h2]
  ring

theorem distinct_shifts (h : (2:A) ≠ 0) (a b : AddChar A ℂ) (x : A) :
    ‖S a (x+1) * S b (x-1)‖ ≤ 1 +
      (if x = -1 then (Fintype.card A:ℝ) else 0) +
      (if x = 1 then (Fintype.card A:ℝ) else 0) := by
  have ho : (1:A) ≠ -1 := fun he => h (by
    rw [← one_add_one_eq_two,add_eq_zero_iff_eq_neg]; exact he)
  rw [norm_mul]
  refine (mul_le_mul (norm_S _ _) (norm_S _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (norm_S a _))).trans ?_
  rw [add_eq_zero_iff_eq_neg,sub_eq_zero]
  by_cases h1 : x = -1
  · simp [h1,ho.symm]
  simp only [if_neg h1,one_mul]
  by_cases h2 : x = 1 <;> simp [h2]

theorem lemma_9_1 (h : (2:A) ≠ 0) (a b ρ : AddChar A ℂ) :
    ‖constrained a b ρ‖ ≤ 3 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card A by positivity)
  rw [← Complex.norm_natCast,← norm_mul,pair_fourier,Complex.norm_natCast]
  refine le_trans (b:=∑ x : A, ((1:ℝ) +
      (if x = -1 then (Fintype.card A:ℝ) else 0) +
      (if x = 1 then (Fintype.card A:ℝ) else 0))) (norm_sum_le_of_le _ ?_) ?_
  · intro x _
    rw [norm_mul,AddChar.norm_apply,one_mul]
    exact distinct_shifts h a b x
  simp [sum_add_distrib]
  linarith

end
end FunctionFieldSarkozy.Paper.Tail
