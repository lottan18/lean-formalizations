import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Variance on smaller cubes

Lott–Magyar–Ponagandla, arXiv:2609.13126v4, Section 9, equations (9.2)–(9.5).
The shifts for the manuscript are `u ↦ q • u` with `u ∈ {0,…,ℓ-1}ᵈ`.
-/

open Finset
namespace LottTheorems.Simplex
noncomputable section
variable {G U : Type*} [AddCommGroup G] [DecidableEq G]

/-- The convolution of the indicator of A with the uniform measure on the indexed shifts. -/
def localDensity (s : Finset U) (shift : U → G) (A : Finset G) (x : G) : ℝ :=
  (∑ u ∈ s, if x - shift u ∈ A then (1 : ℝ) else 0) / s.card

theorem localDensity_nonneg (s : Finset U) (shift : U → G) (A : Finset G) (x : G) :
    0 ≤ localDensity s shift A x := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

theorem localDensity_le_one {s : Finset U} (hs : s.Nonempty) (shift : U → G)
    (A : Finset G) (x : G) : localDensity s shift A x ≤ 1 := by
  have h : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  apply (div_le_iff₀ h).mpr
  calc
    _ ≤ ∑ _u ∈ s, (1 : ℝ) := sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = _ := by simp

/-- Equation (9.2). Translations preserve the column sums of the incidence matrix. -/
theorem sum_localDensity {s : Finset U} (hs : s.Nonempty) (shift : U → G) (A P : Finset G)
    (hAP : ∀ a ∈ A, ∀ u ∈ s, a + shift u ∈ P) :
    ∑ x ∈ P, localDensity s shift A x = (A.card : ℝ) := by
  classical
  have col (u : U) (hu : u ∈ s) :
      (∑ x ∈ P, if x-shift u ∈ A then (1 : ℝ) else 0) = A.card := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    apply Nat.cast_inj.mpr
    apply card_bij (fun x _ ↦ x - shift u)
    · intro x hx
      exact (mem_filter.mp hx).2
    · intro x _ y _ hxy
      exact sub_left_injective hxy
    · intro a ha
      exact ⟨a + shift u, mem_filter.mpr ⟨hAP a ha u hu, by simpa using ha⟩, by simp⟩
  simp only [localDensity, ← Finset.sum_div]
  rw [sum_comm, sum_congr rfl col, sum_const, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast hs.card_pos.ne'

/-- Every nonzero value lies in the chosen sumset. -/
theorem localDensity_eq_zero_off {s : Finset U} (shift : U → G) (A P : Finset G)
    (hAP : ∀ a ∈ A, ∀ u ∈ s, a + shift u ∈ P) {x : G} (hx : x ∉ P) :
    localDensity s shift A x = 0 := by
  unfold localDensity
  apply (div_eq_zero_iff).mpr (Or.inl ?_)
  apply sum_eq_zero
  intro u hu
  apply if_neg
  intro ha
  exact hx (by simpa using hAP (x-shift u) ha u hu)

/-- Equation (9.2) on the entire ambient lattice, by finite support. -/
theorem tsum_localDensity {s : Finset U} (hs : s.Nonempty) (shift : U → G) (A P : Finset G)
    (hAP : ∀ a ∈ A, ∀ u ∈ s, a + shift u ∈ P) :
    ∑' x, localDensity s shift A x = (A.card : ℝ) := by
  rw [tsum_eq_sum (fun x hx ↦ localDensity_eq_zero_off shift A P hAP hx)]
  exact sum_localDensity hs shift A P hAP

/-- Equations (9.3) and (9.4), bounding the second moment by the first. -/
theorem localDensity_sq_sum_le {s : Finset U} (hs : s.Nonempty) (shift : U → G)
    (A P : Finset G) (hAP : ∀ a ∈ A, ∀ u ∈ s, a + shift u ∈ P)
    {M : ℝ} (hM : ∀ x ∈ P, localDensity s shift A x ≤ M) :
    ∑ x ∈ P, localDensity s shift A x ^ 2 ≤ M * A.card := by
  rw [← sum_localDensity hs shift A P hAP, mul_sum]
  apply sum_le_sum
  intro x hx
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hM x hx) (localDensity_nonneg s shift A x)

private lemma sum_sub_const_sq {ι : Type*} (P : Finset ι) (f : ι → ℝ) (a : ℝ) :
    ∑ x ∈ P, (f x-a)^2 = (∑ x ∈ P, f x^2) - (2*a)*(∑ x ∈ P, f x) + P.card*a^2 := by
  simp only [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  ring

/-- Equation (9.5), retaining the exact boundary term. In the paper `B=[N]ᵈ`,
`P=[N+qℓ]ᵈ`, `D=(N/ℓ)^c`, and the smaller-scale induction supplies `hcap`. -/
theorem balanced_localDensity_variance {s : Finset U} (hs : s.Nonempty) (shift : U → G)
    (A B P : Finset G) (hAB : A ⊆ B) (hBP : ∀ a ∈ B, ∀ u ∈ s, a + shift u ∈ P)
    {α D : ℝ} (hcard : (A.card : ℝ) = α*B.card)
    (hcap : ∀ x ∈ P, localDensity s shift A x ≤ α*D) :
    ∑ x ∈ P, (localDensity s shift A x - α*localDensity s shift B x)^2 ≤
      2*α^2*B.card*(D-1) + 4*α^2*((P.card : ℝ)-B.card) := by
  let f := localDensity s shift A
  let g := localDensity s shift B
  have hAP := fun a (ha : a ∈ A) ↦ hBP a (hAB ha)
  have hf : ∑ x ∈ P, (f x-α)^2 ≤ α^2*B.card*(D-1) + α^2*((P.card:ℝ)-B.card) := by
    rw [sum_sub_const_sq, sum_localDensity hs shift A P hAP]
    have h := localDensity_sq_sum_le hs shift A P hAP hcap
    dsimp [f]
    rw [hcard] at h ⊢
    linarith only [h]
  have hg : ∑ x ∈ P, (g x-1)^2 ≤ (P.card:ℝ)-B.card := by
    rw [sum_sub_const_sq, sum_localDensity hs shift B P hBP]
    have h := localDensity_sq_sum_le hs shift B P hBP (fun x _ ↦ localDensity_le_one hs shift B x)
    dsimp [g]
    linarith only [h]
  calc
    _ ≤ ∑ x ∈ P, (2*(f x-α)^2 + 2*α^2*(g x-1)^2) := by
      apply sum_le_sum
      intro x _
      change (f x-α*g x)^2 ≤ _
      nlinarith only [sq_nonneg ((f x-α) + α*(g x-1))]
    _ = 2*(∑ x ∈ P, (f x-α)^2) + 2*α^2*(∑ x ∈ P, (g x-1)^2) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by linarith only [hf, mul_le_mul_of_nonneg_left hg (sq_nonneg α)]

/-- The boundary estimate after (9.5), with explicit dimension constant 2ᵈ−1. -/
theorem cube_boundary_ratio_le (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1+t)^d - 1 ≤ (2^d-1)*t := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : (1 : ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+t by linarith)
    rw [pow_succ, pow_succ]
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hpow) (mul_nonneg ht (sub_nonneg.mpr ht1))]

/-- Convert the exact boundary volume into the relative error qℓ/N of (9.5). -/
theorem cube_boundary_volume_le (d : ℕ) {N b : ℝ} (hN : 0 < N) (hb : 0 ≤ b) (hbN : b ≤ N) :
    (N+b)^d-N^d ≤ (2^d-1)*(b/N)*N^d := by
  have hmul : (1+b/N)*N = N+b := by field_simp
  calc
    _ = ((1+b/N)^d-1)*N^d := by rw [sub_mul, ← mul_pow, hmul, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (cube_boundary_ratio_le d (div_nonneg hb hN.le)
      ((div_le_one hN).mpr hbN)) (pow_nonneg hN.le d)

end
end LottTheorems.Simplex
