import LottTheorems.Simplex.ArithmeticRecurrence
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Uniform image moments over prime powers

Iteration in the prime-power exponent and induction on the matrix dimensions
give equation (8.11) of the simplex paper. -/

namespace LottTheorems.Simplex
open Matrix Finset
open scoped Classical
noncomputable section

private theorem matrixImageCard_zero {s t : ℕ} {R : Type*} [CommRing R] :
    matrixImageCard (0 : Matrix (Fin s) (Fin t) R) = 1 := by
  have h : Set.range (0 : Matrix (Fin s) (Fin t) R).mulVec = {0} := by
    ext y
    simp [Set.mem_range, eq_comm]
  rw [matrixImageCard, h]
  simp

private theorem matrixMoment_trivial (R : Type*) [Fintype R] [CommRing R] (s t : ℕ) (τ : ℝ)
    [Subsingleton (Matrix (Fin s) (Fin t) R)] : matrixMoment R s t τ = 1 := by
  have hw (M : Matrix (Fin s) (Fin t) R) : matrixWeight τ M = 1 := by
    rw [Subsingleton.elim M 0, matrixWeight, matrixImageCard_zero]
    simp
  have hc : Fintype.card (Matrix (Fin s) (Fin t) R) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_of_subsingleton 0
  simp [matrixMoment,hw,hc]

private theorem primePower_factor (p m d : ℕ) (hp : 0 < p) (τ : ℝ) :
    ((p^m:ℕ):ℝ)^d * ((p^m:ℕ):ℝ)^(-τ) = ((p:ℝ)^((d:ℝ)-τ))^m := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [Nat.cast_pow, ← Real.rpow_natCast ((p:ℝ)^m) d, ← Real.rpow_add (pow_pos h m),
    ← Real.rpow_natCast_mul h.le, ← Real.rpow_mul_natCast h.le]
  congr 1
  ring

/-- The unnormalized negative image moment remains bounded uniformly in p,m,
as soon as τ exceeds s+t−1. This is (8.11) before division by pᵐˢᵗ. -/
theorem matrixMoment_primePower_bounded (s t : ℕ) (τ : ℝ) (hτ : (s:ℝ)+t-1 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (m : ℕ),
      matrixMoment (ZMod (p^m)) s t τ ≤ C := by
  induction s generalizing t with
  | zero =>
    exact ⟨1,zero_lt_one,fun p _ m => (matrixMoment_trivial (ZMod (p^m)) 0 t τ).le⟩
  | succ s ih =>
    cases t with
    | zero => exact ⟨1,zero_lt_one,fun p _ m => (matrixMoment_trivial (ZMod (p^m)) (s+1) 0 τ).le⟩
    | succ t =>
      push_cast at hτ
      obtain ⟨D,hD,hbound⟩ := ih t (by linarith)
      let d := s+t+1
      let A : ℝ := (s+1:ℕ)*(t+1:ℕ)
      let ρ : ℝ := (2:ℝ)^((d:ℝ)-τ)
      have hδ : (d:ℝ)-τ < 0 := by dsimp [d]; push_cast; linarith
      have hρ : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
      have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hδ
      have hA : 0 ≤ A := by dsimp [A]; positivity
      refine ⟨1+A*D/(1-ρ), by positivity, ?_⟩
      intro p hp m
      have hp' : Nat.Prime p := Fact.out
      have hfac (j : ℕ) : ((p^(j+1):ℕ):ℝ)^d * ((p^(j+1):ℕ):ℝ)^(-τ) ≤ ρ^j := by
        rw [primePower_factor p (j+1) d hp'.pos τ]
        calc
          _ ≤ ρ^(j+1) := pow_le_pow_left₀ (by positivity)
            (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) (by exact_mod_cast hp'.two_le) hδ.le) _
          _ ≤ _ := pow_le_pow_of_le_one hρ.le hρ1.le (Nat.le_succ j)
      have hmain (r : ℕ) : matrixMoment (ZMod (p^r)) (s+1) (t+1) τ ≤
          1+A*D*(∑ j ∈ range r, ρ^j) := by
        induction r with
        | zero =>
          simp only [range_zero, sum_empty, mul_zero, add_zero]
          let : Subsingleton (ZMod (p^0)) := by simpa only [pow_zero] using (inferInstance : Subsingleton (ZMod 1))
          exact (matrixMoment_trivial (ZMod (p^0)) (s+1) (t+1) τ).le
        | succ r ihr =>
          have hstep := matrixMoment_primePower_step p r s t τ
          calc
            _ ≤ _ := hstep
            _ = matrixMoment (ZMod (p^r)) (s+1) (t+1) τ +
                A * (((p^(r+1):ℕ):ℝ)^d*((p^(r+1):ℕ):ℝ)^(-τ)) * matrixMoment (ZMod (p^(r+1))) s t τ := by
              dsimp [A,d]
              ring
            _ ≤ (1+A*D*(∑ j ∈ range r, ρ^j)) + A * ρ^r * D := by
              apply add_le_add ihr
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hfac r) hA) (hbound p (r+1))
                (matrixMoment_nonneg ..) (mul_nonneg hA (pow_nonneg hρ.le _))
            _ = _ := by rw [sum_range_succ]; ring
      apply (hmain m).trans
      refine add_le_add le_rfl ?_
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hD.le)
      rw [← one_div, le_div_iff₀ (sub_pos.mpr hρ1), geom_sum_mul_neg]
      linarith [pow_nonneg hρ.le m]

end
end LottTheorems.Simplex
