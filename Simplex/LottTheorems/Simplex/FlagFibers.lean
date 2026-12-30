import LottTheorems.Simplex.MatrixDyadic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Combining the flag count and row-lattice multiplicities in Appendix B
For one dyadic height class, the number of flags and the sizes of their
fibers are bounded independently. Their product cancels exactly the two
determinant denominator factors in the fixed-lattice point estimate.
-/
namespace LottTheorems.Simplex
open Finset
noncomputable section

/-- Counting every element of a finite set over the image of its flag map. -/
theorem card_le_mul_fiber_bound {α β : Type*} (S : Finset α) (flag : α → β) [DecidableEq β]
    {H B : ℝ} (hB : 0 ≤ B) (hFlags : ((S.image flag).card : ℝ) ≤ H)
    (hFiber : ∀ f ∈ S.image flag, ((S.filter (fun x => flag x = f)).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ H*B := by
  classical
  have hc := card_eq_sum_card_fiberwise (s := S) (t := S.image flag)
    (f := flag) (fun x hx => mem_image_of_mem flag hx)
  calc
    (S.card : ℝ) = ∑ f ∈ S.image flag, ((S.filter (fun x => flag x = f)).card : ℝ) := by
      exact_mod_cast hc
    _ ≤ ∑ _ ∈ S.image flag, B := sum_le_sum hFiber
    _ = ((S.image flag).card : ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hFlags hB

/-- Exact cancellation for one rank-and-height cell. For row ranks a and b
the two height exponents of B.3 are n−b and n−a. -/
theorem matrix_flag_cell_le {α β : Type*} [DecidableEq β]
    (S : Finset α) (flag : α → β) {s t a b n j l : ℕ}
    {R C₁ C₂ : ℝ} (hR : 0 ≤ R) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (ha : a ≤ s) (hb : b ≤ t) (hst : s+t < n)
    (hFlags : ((S.image flag).card : ℝ) ≤ C₁*2^(j*(n-b)+l*(n-a)))
    (hFiber : ∀ f ∈ S.image flag, ((S.filter (fun x => flag x = f)).card : ℝ) ≤
       C₂*R^(a*s+b*t)/2^(j*s+l*t)) :
    (S.card : ℝ) ≤ C₁*C₂*R^(a*s+b*t)*(2:ℝ)^(j*(n-b-s))*(2:ℝ)^(l*(n-a-t)) := by
  have hleft : n-b-s+s = n-b := Nat.sub_add_cancel (by omega)
  have hright : n-a-t+t = n-a := Nat.sub_add_cancel (by omega)
  have hsum : j*(n-b)+l*(n-a) = (j*s+l*t)+(j*(n-b-s)+l*(n-a-t)) := by
    nlinarith only [congrArg (fun x => j*x) hleft,congrArg (fun x => l*x) hright]
  refine (card_le_mul_fiber_bound S flag (by positivity) hFlags hFiber).trans_eq ?_
  rw [hsum,pow_add,pow_add]
  field_simp
  ring

/-- Summing the actual fibers of a rectangular dyadic partition. -/
theorem matrix_flag_rectangle_le {α : Type*} (S : Finset α) (bin : α → ℕ × ℕ)
    {J L p q : ℕ} {C : ℝ} (hbin : ∀ x ∈ S, (bin x).1 ≤ J ∧ (bin x).2 ≤ L)
    (hcell : ∀ j ≤ J, ∀ l ≤ L, ((S.filter (fun x => bin x = (j,l))).card : ℝ) ≤
      C*((2:ℝ)^(j*p)*(2:ℝ)^(l*q))) :
    (S.card : ℝ) ≤ C*(∑ j ∈ range (J+1), ∑ l ∈ range (L+1), (2:ℝ)^(j*p)*(2:ℝ)^(l*q)) := by
  classical
  let T := (range (J+1)).product (range (L+1))
  have hT (x : α) (hx : x ∈ S) : bin x ∈ T :=
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (hbin x hx).1),
      mem_range.mpr (Nat.lt_succ_iff.mpr (hbin x hx).2)⟩
  have hn := card_eq_sum_card_fiberwise hT
  calc
    (S.card:ℝ) = ∑ x ∈ T, ((S.filter (fun y => bin y=x)).card : ℝ) := by exact_mod_cast hn
    _ ≤ ∑ x ∈ T, C*((2:ℝ)^(x.1*p)*(2:ℝ)^(x.2*q)) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
      exact hcell _ (Nat.lt_succ_iff.mp (mem_range.mp hx₁)) _ (Nat.lt_succ_iff.mp (mem_range.mp hx₂))
    _ = _ := by dsimp only [T]; rw [← mul_sum]; congr 1; exact Finset.sum_product _ _ _

end
end LottTheorems.Simplex
