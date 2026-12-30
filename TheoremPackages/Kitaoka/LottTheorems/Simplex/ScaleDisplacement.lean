import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the displacement error in (9.6)
The last calculation before (9.8) sums over q and primitive numerators and enlarges
the θ-box to all of ℝᴱ. The sup norm is the canonical norm on `E → ℝ`.
-/
namespace LottTheorems.Simplex
noncomputable section
open Finset MeasureTheory

def displacementProfile (E : Type*) [Fintype E] (N : ℝ) (θ : E → ℝ) : ℝ :=
  ((1+N^2*‖θ‖)^((Fintype.card E)+2))⁻¹

private lemma displacementProfile_one (E : Type*) [Fintype E] (θ : E → ℝ) :
    displacementProfile E 1 θ = (1+‖θ‖)^(-(((Fintype.card E)+2:ℕ):ℝ)) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  simp [displacementProfile]

private lemma displacementProfile_smul (E : Type*) [Fintype E] (N : ℝ) (θ : E → ℝ) :
    displacementProfile E 1 (N^2 • θ) = displacementProfile E N θ := by
  simp [displacementProfile, norm_smul, Real.norm_eq_abs]

theorem integrable_displacementProfile (E : Type*) [Fintype E] {N : ℝ} (hN : 0 < N) :
    Integrable (displacementProfile E N) := by
  have h : Integrable (displacementProfile E 1) := by
    simp_rw [show displacementProfile E 1 = (fun θ ↦ (1+‖θ‖)^(-(((Fintype.card E)+2:ℕ):ℝ))) from
      funext (displacementProfile_one E)]
    apply integrable_one_add_norm
    simp
  simpa only [displacementProfile_smul] using h.comp_smul (sq_pos_of_pos hN).ne'

/-- The dilation N²θ contributes the exact Jacobian factor N⁻²ᴸ. -/
theorem integral_displacementProfile (E : Type*) [Fintype E] (N : ℝ) :
    (∫ θ, displacementProfile E N θ) = (N^(2*(Fintype.card E)))⁻¹ * ∫ θ, displacementProfile E 1 θ := by
  simpa only [displacementProfile_smul, Module.finrank_pi,
    smul_eq_mul, ← pow_mul] using Measure.integral_comp_smul_of_nonneg
      (volume : Measure (E → ℝ)) (displacementProfile E 1) (N^2) (hR := sq_nonneg N)

/-- The error in the last display before (9.8) is O_E(c N⁻²ᴸ). Denominators are n+1,
and B may be the primitive numerators inside any cutoff. No overlap restriction on the
real integration boxes is required for this upper bound. -/
theorem major_displacement_error_le (E : Type*) [Fintype E] (Q : Finset ℕ)
    (B : (n : ℕ) → Finset (E → ZMod (n+1)))
    (D : (n : ℕ) → (E → ZMod (n+1)) → Set (E → ℝ))
    {c N : ℝ} (hc : 0 ≤ c) (hN : 0 < N) :
    (∑ n ∈ Q, ∑ a ∈ B n, ∫ θ in D n a,
        c/(((n:ℝ)+1)*(1+N^2*‖θ‖))^((Fintype.card E)+2)) ≤
      (∑' n : ℕ, 1/((n:ℝ)+1)^2) * c * (N^(2*(Fintype.card E)))⁻¹ * ∫ θ, displacementProfile E 1 θ := by
  classical
  let I := ∫ θ, displacementProfile E N θ
  have hnn (θ : E → ℝ) : 0 ≤ displacementProfile E N θ := by dsimp [displacementProfile]; positivity
  have hI : 0 ≤ I := integral_nonneg hnn
  have hs : Summable (fun n : ℕ ↦ 1/((n:ℝ)+1)^2) := by
    simpa (disch := positivity) [abs_of_nonneg] using
      (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  have he (n : ℕ) (a : E → ZMod (n+1)) : (∫ θ in D n a,
      c/(((n:ℝ)+1)*(1+N^2*‖θ‖))^((Fintype.card E)+2)) ≤ c/((n:ℝ)+1)^((Fintype.card E)+2)*I := by
    have hfe (θ : E → ℝ) : c/(((n:ℝ)+1)*(1+N^2*‖θ‖))^((Fintype.card E)+2) =
        (c/((n:ℝ)+1)^((Fintype.card E)+2))*displacementProfile E N θ := by
      simp only [displacementProfile, mul_pow, div_eq_mul_inv, mul_inv_rev]
      ring
    simp_rw [hfe]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_displacementProfile E hN)
      (Filter.Eventually.of_forall hnn)) (by positivity)
  calc
    _ ≤ ∑ n ∈ Q, (1/((n:ℝ)+1)^2)*(c*I) := by
      apply sum_le_sum
      intro n _
      have hn : 0 < (n:ℝ)+1 := by positivity
      have hb : ((B n).card:ℝ) ≤ ((n:ℝ)+1)^(Fintype.card E) := by
        exact_mod_cast ((B n).card_le_univ.trans_eq (by simp : Fintype.card (E → ZMod (n+1)) = (n+1)^(Fintype.card E)))
      calc
        _ ≤ ∑ _a ∈ B n, c/((n:ℝ)+1)^((Fintype.card E)+2)*I := sum_le_sum fun a _ ↦ he n a
        _ = ((B n).card:ℝ)*(c/((n:ℝ)+1)^((Fintype.card E)+2)*I) := by simp
        _ ≤ ((n:ℝ)+1)^(Fintype.card E)*(c/((n:ℝ)+1)^((Fintype.card E)+2)*I) := mul_le_mul_of_nonneg_right hb (by positivity)
        _ = _ := by rw [pow_add]; field_simp [hn.ne']
    _ = (∑ n ∈ Q, 1/((n:ℝ)+1)^2)*(c*I) := (sum_mul Q _ _).symm
    _ ≤ (∑' n : ℕ, 1/((n:ℝ)+1)^2)*(c*I) := mul_le_mul_of_nonneg_right
      (hs.sum_le_tsum _ (fun _ _ ↦ by positivity)) (mul_nonneg hc hI)
    _ = _ := by dsimp [I]; rw [integral_displacementProfile]; ring

end
end LottTheorems.Simplex
