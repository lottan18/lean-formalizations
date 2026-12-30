import LottTheorems.Simplex.ScaleTorsion
import LottTheorems.Simplex.ScaleArcs
import LottTheorems.Simplex.PhaseSplit

/-! Fourier phases for nearby distance targets that agree modulo all small integers. -/
namespace LottTheorems.Simplex
open Finset MeasureTheory UnitAddTorus CircleMethod
noncomputable section
variable {K d N m : ℕ}

abbrev EdgeTarget (K : ℕ) := SimplexEdge K → ℤ

def CloseTargets (N m : ℕ) (δ : ℝ) (v w : EdgeTarget K) : Prop :=
  ∀ e, (m:ℤ) ∣ (v-w) e ∧ |((v-w) e : ℝ)| ≤ δ*(N:ℝ)^2

theorem targetPhase_norm (v : EdgeTarget K) (β : UnitAddTorus (SimplexEdge K)) :
    ‖mFourier v β‖ = 1 := by
  simp only [mFourier, fourier_apply, ContinuousMap.coe_mk, norm_prod,
    Circle.norm_coe,Finset.prod_const_one]

theorem targetPhase_eval (v : EdgeTarget K) (θ : SimplexEdge K → ℝ) :
    mFourier v (fun e => (θ e : UnitAddCircle)) = stdExp (∑ e, θ e * (v e : ℝ)) := by
  change (∏ e, fourier (v e) (θ e : UnitAddCircle)) = _
  simp only [fourier_coe_apply,Complex.ofReal_one,div_one,stdExp_def,
    Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  apply prod_congr rfl
  intro e _
  congr 1
  push_cast
  ring

theorem phase_small_on_major {Q δ : ℝ} (hQ : 0 ≤ Q) (hδ : 0 ≤ δ) (hN : 0 < N)
    {v w : EdgeTarget K} (h : CloseTargets N (Nat.factorial ⌊Q⌋₊) δ v w)
    {β : UnitAddTorus (SimplexEdge K)} (hβ : β ∈ torusMajorArcs Q N) :
    ‖mFourier (v-w) β - 1‖ ≤ 2*Real.pi*(Fintype.card (SimplexEdge K))*(Q*δ) := by
  simp only [torusMajorArcs, Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq] at hβ
  obtain ⟨q,⟨hq,hqQ⟩,ha⟩ := hβ
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hdvd : (q:ℤ) ∣ (Nat.factorial ⌊Q⌋₊ : ℤ) := by
    exact_mod_cast Nat.dvd_factorial hq (Nat.le_floor hqQ)
  choose a _ θ hθ he using fun e => exists_rational_center q hq (β e) _ (ha e)
  choose b hb using fun e => dvd_trans hdvd (h e).1
  have heq : β = fun e => (((a e:ℝ)/q + θ e : ℝ) : UnitAddCircle) := by
    funext e
    rw [he, AddCircle.coe_add]
  have hi : ∑ e, ((a e:ℝ)/q + θ e)*((v-w) e:ℝ) =
      (∑ e, θ e*((v-w) e:ℝ)) + ((∑ e, (a e:ℤ)*b e:ℤ):ℝ) := by
    rw [Int.cast_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [hb]
    push_cast
    field_simp
    <;> ring
  rw [heq,targetPhase_eval, hi, stdExp_add_intCast]
  apply (show ‖stdExp (∑ e, θ e*((v-w) e:ℝ)) - 1‖ ≤
      2*Real.pi*|∑ e, θ e*((v-w) e:ℝ)| by
        simpa using norm_stdExp_sub_stdExp_le (∑ e, θ e*((v-w) e:ℝ)) 0).trans
  rw [mul_assoc (2*Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g := fun _ => Q*δ) ?_).trans_eq (by simp)
  intro e _
  rw [abs_mul]
  have heθ : |θ e| ≤ Q/(N:ℝ)^2 := (hθ e).trans (div_le_self (by positivity) hq')
  refine (mul_le_mul heθ (h e).2 (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

end
end LottTheorems.Simplex
