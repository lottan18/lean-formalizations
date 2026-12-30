import LottTheorems.Simplex.MajorComparisonNorms
import LottTheorems.Simplex.ScaleInduction
import LottTheorems.Simplex.ScaleSide

/-! Equation (9.6) at the moving scale, with an explicit constant. -/
namespace LottTheorems.Simplex
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

def majorComparisonConstant (K d : ℕ) : ℝ :=
  1 + (2:ℝ)^((K:ℝ)*d/2)*majorVarianceFactor d + 12*Real.pi*Fintype.card (SimplexEdge K)*d

theorem majorComparisonConstant_pos (K d : ℕ) : 0 < majorComparisonConstant K d := by
  unfold majorComparisonConstant majorVarianceFactor
  positivity

private theorem majorComparison_scale {N : ℕ} (K d : ℕ) (hN : 0 < N) (α : ℝ) :
    ((2*N:ℕ):ℝ)^((K:ℝ)*d/2) * (α*Real.sqrt ((N:ℝ)^d))^K =
      (2:ℝ)^((K:ℝ)*d/2) * (α^K*(N:ℝ)^(K*d)) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have he : Real.sqrt ((N:ℝ)^d)^K = (N:ℝ)^((K:ℝ)*d/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hn.le,← Real.rpow_mul_natCast hn.le]
    congr 1
    ring
  have hh : (N:ℝ)^((K:ℝ)*d/2) * (N:ℝ)^((K:ℝ)*d/2) = (N:ℝ)^(K*d) := by
    rw [← Real.rpow_add hn,← Real.rpow_natCast (N:ℝ) (K*d)]
    congr 1
    push_cast
    ring
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hn.le,mul_pow,he,← hh]
  ring

private theorem majorComparison_algebra {K d N : ℕ} (hN : 0 < N)
    {α X W Y V H B : ℝ} (ha : 0 < α) (hw : 0 ≤ W) (hv : 0 ≤ V) (hh : 0 ≤ H)
    (hy : 0 ≤ Y) (hY : Y ≤ H) (hB : B ≤ 2*(α^K * (N:ℝ)^(K*d)))
    (hx : X ≤ majorVarianceFactor d * (α*Real.sqrt ((N:ℝ)^d))^K * V) :
    ((2*N:ℕ):ℝ)^((K:ℝ)*d/2) * X * W +
      (6*Real.pi*Fintype.card (SimplexEdge K)*d*Y) * B ≤
    (V*W+H) * (majorComparisonConstant K d * (α^K*(N:ℝ)^(K*d))) := by
  let U := α^K*(N:ℝ)^(K*d)
  let D := 6*Real.pi*Fintype.card (SimplexEdge K)*d
  let E := (2:ℝ)^((K:ℝ)*d/2)*majorVarianceFactor d
  have hU : 0 ≤ U := by unfold U; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hE : 0 ≤ E := by unfold E majorVarianceFactor; positivity
  have he : E ≤ majorComparisonConstant K d := by
    unfold majorComparisonConstant
    change E ≤ 1 + E + _
    linarith only [show 0 ≤ 12*Real.pi*Fintype.card (SimplexEdge K)*d by positivity]
  have hd : D * 2 ≤ majorComparisonConstant K d := by
    unfold majorComparisonConstant
    change D * 2 ≤ 1 + E + _
    unfold D
    linarith only [hE]
  rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ ((2*N:ℕ):ℝ)^((K:ℝ)*d/2) *
          (majorVarianceFactor d * (α*Real.sqrt ((N:ℝ)^d))^K * V) * W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) hw
      _ = (V*W)*(E*U) := by
        rw [← mul_assoc, mul_left_comm ((_:ℝ)^((K:ℝ)*d/2)) (majorVarianceFactor d),
          majorComparison_scale K d hN]
        unfold E U
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hU) (mul_nonneg hv hw)
  · calc
      _ ≤ D*Y*(2*U) := mul_le_mul_of_nonneg_left hB (mul_nonneg hD hy)
      _ = Y * (D * 2 * U) := by ring
      _ ≤ _ := mul_le_mul hY (mul_le_mul_of_nonneg_right hd hU) (by positivity) hh

/-- The comparison for the actual mixed Fourier inputs, in the normalization
accepted by major_boxes_small. The smoothing side is the same floor used by
gridSide_scale and gridSide_displacement. -/
theorem major_comparison {K d N q j : ℕ} [NeZero q] {Δ : Fin K → Point d}
    {A : Finset (Point d)} {α c M : ℝ} (a : SimplexEdge K → ZMod q)
    (θ : SimplexEdge K → ℝ) (hK : 2 ≤ K) (hc : 0 < c) (hc1 : c < 1)
    (hα : 0 < α) (hcard : (A.card:ℝ) = α*(N:ℝ)^d)
    (hsub : A ⊆ box d N) (hfree : ¬HasSimilarCopy Δ A)
    (hM : M ≤ α*(N:ℝ)^c) (hind : SmallerScaleBound Δ M c N) (hj : j < K)
    (hlarge : 2 ≤ c*N/((q:ℝ)*(1+(N:ℝ)^2*‖θ‖))^(K.choose 2+3)) :
    let t := (q:ℝ)*(1+(N:ℝ)^2*‖θ‖)
    let ℓ := gridSide (K.choose 2) c N t
    ‖configurationFourierSum N (balancedInputs (fun _ => indicatorWeight A) (fun _ _ => α) j)
      ((fun i => (θ i : UnitAddCircle)) + rationalCenter a)‖ /
      (majorComparisonConstant K d * (α^K * (N:ℝ)^(K*d))) ≤
      densityMultiplier K c ((N:ℝ)/ℓ) *
        ((modularNumeratorWeight (balancedCutTau K d)
            (fun e => a ((orderedEdgeEquiv K).symm e))).toReal *
          minorProduct (2*N) (2*balancedCutTau K d) (fun i => (θ i : UnitAddCircle))) +
        c/t^(K.choose 2+2) := by
  intro t ℓ
  have hn : 0 < N := by
    by_contra! hn
    have hN : N = 0 := by omega
    norm_num [hN] at hlarge
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hq := NeZero.pos q
  have hq' := (Nat.cast_pos.mpr hq : 0 < (q:ℝ))
  have hqt : (q:ℝ) ≤ t := le_mul_of_one_le_right hq'.le
    (le_add_of_nonneg_right (by positivity))
  have ht : 1 ≤ t := le_trans (by exact_mod_cast hq : (1:ℝ) ≤ q) hqt
  have hℓ : 1 ≤ ℓ := (gridSide_bounds (K.choose 2) hlarge).1
  have hr : ((q*ℓ:ℕ):ℝ)/N ≤ c := by
    rw [Nat.cast_mul]
    exact (gridSide_scale (K.choose 2) hc hn' ht hq'.le hqt hlarge).2
  have hs : q*ℓ < N := Nat.cast_lt.mp ((div_lt_one hn').mp (hr.trans_lt hc1))
  have hℓN := (Nat.le_mul_of_pos_left ℓ hq).trans_lt hs
  let _ : NeZero N := ⟨hn.ne'⟩
  let _ : NeZero ℓ := ⟨by omega⟩
  have hmult : 0 ≤ densityMultiplier K c ((N:ℝ)/ℓ) := by
    unfold densityMultiplier
    positivity
  have hD := majorComparisonConstant_pos K d
  have hθ := gridSide_displacement (K.choose 2) hc.le hn'.le (norm_nonneg θ) hq'
  apply (div_le_iff₀ (by positivity)).mpr
  refine (major_pointwise hK hs.le a θ _).trans ?_
  rw [show 6*Real.pi*Fintype.card (SimplexEdge K)*d*N*‖θ‖*((q:ℝ)*ℓ) =
        6*Real.pi*Fintype.card (SimplexEdge K)*d*((N:ℝ)*‖θ‖*q*ℓ) by ring]
  exact majorComparison_algebra hn hα (majorPointWeight_nonneg (2*N) d a _) hmult
    (by positivity) (by positivity) hθ (major_mixed_l1 hsub hα.le hcard hj)
    (major_mixed_l2 hsub hfree hq hℓ hs.le hc.le hα.le hM hcard hr (hind ℓ hℓ hℓN) hj)

end
end LottTheorems.Simplex
