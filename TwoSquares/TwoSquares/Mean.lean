import TwoSquares.Pairs

/-! # An elementary averaged quadratic estimate
Open the square and sum the linear character in n first. For each nonzero
difference x²−y² the number of representations is controlled by divisors.
-/
noncomputable section
namespace TwoSquares.Minor
open Finset CircleMethod
open scoped ComplexConjugate

def wave (s : Finset ℕ) (w f : ℕ → ℝ) : ℂ :=
  ∑ x ∈ s, (w x : ℂ) * stdExp (f x)

def quad (s : Finset ℕ) (w : ℕ → ℝ) (θ : ℝ) : ℂ :=
  wave s w (fun x ↦ (x : ℝ)^2*θ)

theorem energy (s : Finset ℕ) (w f : ℕ → ℝ) :
    ‖wave s w f‖^2 =
    ∑ x ∈ s, ∑ y ∈ s, w x * w y * (stdExp (f x - f y)).re := by
  have he : ((‖wave s w f‖^2 : ℝ) : ℂ) =
      ∑ x ∈ s, ∑ y ∈ s, ((w x * w y : ℝ) : ℂ) * stdExp (f x - f y) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, wave, map_sum, sum_mul_sum]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_stdExp, sub_eq_add_neg, stdExp_add]
    push_cast
    ring
  have h := congrArg Complex.re he
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul] using h

theorem linear_re_bound (M : ℕ) (β : ℝ) :
    ∑ n ∈ Icc 1 M, (stdExp ((n : ℝ)*β)).re ≤ Real.linearExpBound M β := by
  rw [← Complex.re_sum]
  apply (Complex.re_le_norm _).trans
  have h := norm_sum_Ico_stdExp_linear_le_linearExpBound
    (a := 1) (b := (M : ℤ)+1) (N := M) (by omega) β 0
  apply le_trans _ h
  apply le_of_eq
  congr 1
  refine sum_bij (fun n _ ↦ (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_Icc] at hn
    rw [mem_Ico]
    omega
  · intro n _ m _ he
    omega
  · intro z hz
    rw [mem_Ico] at hz
    exact ⟨z.toNat, mem_Icc.mpr (by omega), by omega⟩
  · intro n _
    simp [mul_comm]

theorem stdExp_re_neg (x : ℝ) : (stdExp (-x)).re = (stdExp x).re := by
  rw [← star_stdExp, Complex.star_def, Complex.conj_re]

def meanTerm (M : ℕ) (w : ℕ → ℝ) (θ : ℝ) (x y : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 M, w x * w y * (stdExp
    ((x : ℝ)^2 * (n*θ) - (y : ℝ)^2 * (n*θ))).re

theorem meanTerm_swap (M : ℕ) (w : ℕ → ℝ) (θ : ℝ) (x y : ℕ) :
    meanTerm M w θ y x = meanTerm M w θ x y := by
  unfold meanTerm
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_comm (w y), ← neg_sub ((x : ℝ)^2 * (n*θ)), stdExp_re_neg]

theorem average_bound {s : Finset ℕ} {K : ℕ} (hk : ∀ x ∈ s, x ≤ K)
    {w : ℕ → ℝ} {B : ℝ} (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ B)
    {θ : ℝ} {r : ℚ} (hr : |θ - r| ≤ 1 / (r.den : ℝ)^2)
    (M : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∑ n ∈ Icc 1 M, ‖quad s w (n*θ)‖^2 ≤
      s.card * (B^2*M) + 2 * divisorLoss K δ * B^2 *
      (((K : ℝ)^2 / r.den + 1) * (3*M + r.den * (1 + Real.log (r.den : ℝ)))) := by
  let g (n : ℕ) := B^2 * Real.linearExpBound M (n*θ)
  have low (x y : ℕ) (hx : x ∈ s) (hy : y ∈ s) :
      0 ≤ w x*w y ∧ w x*w y ≤ B^2 := by
    rw [sq]
    exact ⟨mul_nonneg (hw x hx).1 (hw y hy).1, mul_le_mul (hw x hx).2
      (hw y hy).2 (hw y hy).1 ((hw x hx).1.trans (hw x hx).2)⟩
  have step (x : ℕ) (hx : x ∈ s) (y : ℕ) (hy : y ∈ s) (hyx : y ≤ x) :
      meanTerm M w θ x y ≤ g (x^2-y^2) := by
    have hlin := linear_re_bound M (((x^2-y^2 : ℕ) : ℝ) * θ)
    unfold meanTerm
    rw [← mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_right (low x y hx hy).2 (Real.linearExpBound_nonneg M _))
    apply mul_le_mul_of_nonneg_left _ (low x y hx hy).1
    apply le_trans _ hlin
    apply le_of_eq
    refine sum_congr rfl fun n _ ↦ ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_left hyx 2)]
    push_cast
    ring_nf
  have diagonal (x : ℕ) (hx : x ∈ s) : meanTerm M w θ x x ≤ B^2*M := by
    simpa [g] using step x hx x hx le_rfl
  have off (x : ℕ) (hx : x ∈ s) (y : ℕ) (hy : y ∈ s) (hyx : y < x) :
      meanTerm M w θ x y ≤ g (x^2-y^2) ∧ meanTerm M w θ y x ≤ g (x^2-y^2) :=
    ⟨step x hx y hy hyx.le, (meanTerm_swap M w θ x y).trans_le (step x hx y hy hyx.le)⟩
  have hmean : (∑ n ∈ Icc 1 M, ‖quad s w (n*θ)‖^2) =
      ∑ x ∈ s, ∑ y ∈ s, meanTerm M w θ x y := by
    simp only [quad, energy, meanTerm]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  rw [hmean]
  apply (double_sum_bound hk (g := g) (fun n ↦ mul_nonneg (sq_nonneg _) (Real.linearExpBound_nonneg _ _))
    diagonal off hd).trans
  apply add_le_add_right
  unfold g
  rw [← mul_sum, ← mul_assoc]
  have hs := PaperLib.Real.sum_Icc_linearExpBound_le (M := K^2) (N := M) (p := r.num)
    (q := r.den) (α := θ) r.pos r.reduced (by simpa only [Rat.cast_def] using hr)
  rw [Nat.cast_pow] at hs
  exact mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg zero_le_two
    (divisorLoss_nonneg K hd)) (sq_nonneg _))

end TwoSquares.Minor
