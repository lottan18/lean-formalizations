import LottTheorems.Simplex.MajorPointRaw
import LottTheorems.Simplex.MajorLiftForm

/-! Proposition 8.3. Combining the smoothed model and the approximation error. -/
namespace LottTheorems.Simplex
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000

theorem majorForm_bound {K d q N ℓ : ℕ} [NeZero q] [NeZero N] (hK : 2 ≤ K)
    (hs : q*ℓ ≤ N) (a : SimplexEdge K → ZMod q) (θ : SimplexEdge K → ℝ)
    (F : Fin K → Point d → ℝ) :
    ‖majorForm N ℓ a θ F‖ ≤ ((2*N:ℕ):ℝ)^((K:ℝ)*d/2) *
      (∏ i, majorSmoothNorm N q ℓ (F i)) *
        majorPointWeight (2*N) d a (fun i => (θ i : UnitAddCircle)) := by
  have hq := NeZero.pos q
  have h := majorRaw_bound hK a (fun i => (θ i : UnitAddCircle))
    (fun i => majorInput N q ℓ (F i))
  simp_rw [majorRecord_l2 _ hs] at h
  rw [prod_mul_distrib, prod_const, card_univ,Fintype.card_fin] at h
  rw [majorForm,norm_div,norm_pow,norm_pow,Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine h.trans_eq ?_
  have he : Real.sqrt ((q:ℝ)^d)^K * Real.sqrt ((q:ℝ)^d)^K = ((q:ℝ)^d)^K := by
    rw [← mul_pow,← pow_two,Real.sq_sqrt (by positivity)]
  rw [← he]
  ring

/-- The actual pointwise estimate, with the constants and box lengths explicit. -/
theorem major_pointwise {K d q N ℓ : ℕ} [NeZero q] [NeZero ℓ] [NeZero N]
    (hK : 2 ≤ K) (hs : q*ℓ ≤ N) (a : SimplexEdge K → ZMod q) (θ : SimplexEdge K → ℝ)
    (F : Fin K → Point d → ℝ) :
    ‖configurationFourierSum N F ((fun i => (θ i : UnitAddCircle)) + rationalCenter a)‖ ≤
      ((2*N:ℕ):ℝ)^((K:ℝ)*d/2) * (∏ i, majorSmoothNorm N q ℓ (F i)) *
        majorPointWeight (2*N) d a (fun i => (θ i : UnitAddCircle)) +
      (6*Real.pi*Fintype.card (SimplexEdge K)*d*N*‖θ‖*((q:ℝ)*ℓ)) *
        ∏ v, ∑ x ∈ box d N, |F v x| := by
  refine (norm_le_norm_sub_add (configurationFourierSum N F _) (majorForm N ℓ a θ F)).trans ?_
  rw [add_comm]
  exact add_le_add (majorForm_bound hK hs a θ F) (majorForm_approx hs a θ F)

end
end LottTheorems.Simplex
