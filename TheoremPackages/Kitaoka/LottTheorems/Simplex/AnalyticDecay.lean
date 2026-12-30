import LottTheorems.Simplex.AnalyticKernel
import LottTheorems.Simplex.CutHS
import OAI.NumberTheory.Ostmann.Preliminaries.SeparatedAdditiveSieve
import Mathlib.Tactic

/-! # The scalar archimedean decay on the major arcs

Lott–Magyar–Ponagandla, arXiv:2609.13126v4, §8.4, proof of the weighted
major-arc moment estimate. The additive large sieve applies to all P rows
of the one-edge kernel when |θ| ≤ 1/(8P).
-/

namespace LottTheorems.Simplex
open Finset CircleMethod

private theorem abs_le_sub_integer {x : ℝ} (hx : |x| ≤ 1/2) (m : ℤ) :
    |x| ≤ |x - (m : ℝ)| := by
  by_cases hm : m = 0
  · simp [hm]
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have htri : |(m : ℝ)| ≤ |x| + |x-(m : ℝ)| := by
    conv_lhs => rw [show (m : ℝ) = x-(x-m) by ring]
    exact abs_sub _ _
  linarith

private theorem major_separation {P : ℕ} {θ : ℝ} (hP : 0 < P) (hθ : |θ| ≤ 1/(8*(P : ℝ))) :
    OAI.Ostmann.CircleSeparated (fun r : Fin P ↦ -2*θ*((r.val : ℝ)+1)) (2*|θ|) := by
  intro u v huv m
  have hN : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hvu : (u.val : ℤ) - (v.val : ℤ) ≠ 0 := by
    intro he
    apply huv
    exact Fin.ext (by omega)
  have hl : (1 : ℝ) ≤ |(u.val : ℝ)-(v.val : ℝ)| := by exact_mod_cast Int.one_le_abs hvu
  have hu : |(u.val : ℝ)-(v.val : ℝ)| ≤ P :=
    abs_le.mpr ⟨by linarith [(show (v.val : ℝ) < P by exact_mod_cast v.isLt), (Nat.cast_nonneg u.val : (0:ℝ) ≤ u.val)],
      by linarith [(show (u.val : ℝ) < P by exact_mod_cast u.isLt), (Nat.cast_nonneg v.val : (0:ℝ) ≤ v.val)]⟩
  let x := -2*θ*((u.val : ℝ)+1) - -2*θ*((v.val : ℝ)+1)
  have he : |x| = 2*|θ| * |(u.val : ℝ)-(v.val : ℝ)| := by
    dsimp [x]
    rw [show -2*θ*((u.val : ℝ)+1) - -2*θ*((v.val : ℝ)+1) =
      (-2)*θ*((u.val : ℝ)-v.val) by ring, abs_mul, abs_mul]
    norm_num
  have hlo : 2*|θ| ≤ |x| := by rw [he]; nlinarith [mul_le_mul_of_nonneg_left hl (abs_nonneg θ)]
  have hhi : |x| ≤ 1/2 := by
    rw [he]
    calc
      _ ≤ 2*(1/(8*(P : ℝ)))*(P : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hθ (by norm_num)) hu (abs_nonneg _) (by positivity)
      _ ≤ 1/2 := by field_simp; linarith
  exact hlo.trans (abs_le_sub_integer hhi m)

/-- Squared form of the scalar decay in §8.4, including θ = 0. The bound
has explicit numerical constant 2. -/
theorem major_edge_decay {P : ℕ} (hP : 0 < P) {θ : ℝ} (hθ : |θ| ≤ 1/(8*(P : ℝ))) :
    (cutOpNorm (oneEdgeKernel P (-2*θ)) / P)^2 ≤ 2/(1 + (P : ℝ)^2*|θ|) := by
  let K := oneEdgeKernel P (-2*θ)
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hunit : cutOpNorm K ^ 2 ≤ (P : ℝ)^2 := by
    simpa [K, oneEdgeKernel, norm_stdExp, sq] using cutOpNorm_sq_le_sum_entries K
  have hnon : 0 ≤ cutOpNorm K := cutOpNorm_nonneg _
  have hsmall : cutOpNorm K ^2 * ((P : ℝ)^2 * |θ|) ≤ (P : ℝ)^2 := by
    by_cases hzero : θ = 0
    · simp [hzero]
    have habs : 0 < |θ| := abs_pos.mpr hzero
    let A := (P : ℝ) + 1/(2*|θ|)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hm : cutOpNorm K ≤ Real.sqrt A := by
      apply cutOpNorm_le _ (Real.sqrt_nonneg _)
      intro f
      apply (sq_le_sq₀ (cutL2_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (cutL2_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt hA, cutL2_sq, cutL2_sq]
      have hu := OAI.Ostmann.separated_additive_sieve _ _ (by positivity : 0 < 2*|θ|)
        (major_separation hP hθ) P 1 f
      have ph (i j : Fin P) : OAI.Ostmann.sieveHalfPhase
          (2*(1+(j.val : ℝ))*(-2*θ*((i.val : ℝ)+1))) = K i j := by
        unfold OAI.Ostmann.sieveHalfPhase K oneEdgeKernel
        rw [stdExp_def]
        congr 1
        push_cast
        ring
      simp only [ph, mul_comm (f _) _] at hu
      exact hu
    have hn := (sq_le_sq₀ hnon (Real.sqrt_nonneg _)).mpr hm
    rw [Real.sq_sqrt hA] at hn
    have hθP : (P : ℝ)*|θ| ≤ 1/8 := by
      have hh := (le_div_iff₀ (by positivity : 0 < 8*(P : ℝ))).mp hθ
      linarith
    have haux : A*|θ| ≤ 1 := by
      dsimp [A]
      rw [add_mul]
      rw [show 1/(2*|θ|)*|θ| = 1/2 by field_simp [habs.ne']]
      linarith
    have hprod := (mul_le_mul_of_nonneg_right hn habs.le).trans haux
    calc
      _ = (cutOpNorm K^2*|θ|)*(P : ℝ)^2 := by ring
      _ ≤ 1 * (P : ℝ)^2 := mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
      _ = _ := one_mul _
  change (cutOpNorm K / (P : ℝ))^2 ≤ _
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hPpos) (by positivity)]
  nlinarith

end LottTheorems.Simplex
