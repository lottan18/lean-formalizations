import LottTheorems.Simplex.MajorNumerators

/-! Weighted major-arc moment over an arbitrary finite set of primitive boxes,
at the doubled physical scale P=2N used by the averaging argument. -/
namespace LottTheorems.Simplex
open MeasureTheory Finset SimplexDensity.LatticeCount
open scoped Classical ENNReal
noncomputable section
variable {K d N n : ℕ}

def majorParameter (N n : ℕ) (θ : SimplexEdge K → ℝ) : ℝ :=
  ((n:ℝ)+1)*(1+(N:ℝ)^2*‖θ‖)

def boxMajorWeight (K d N n : ℕ) (a : SimplexEdge K → ZMod (n+1)) (θ : SimplexEdge K → ℝ) : ℝ :=
  edgeNumerator d a * minorProduct (2*N) (2*balancedCutTau K d) (edgeTorus θ)

theorem boxMajorWeight_nonneg (K d N n : ℕ) (a : SimplexEdge K → ZMod (n+1))
    (θ : SimplexEdge K → ℝ) : 0 ≤ boxMajorWeight K d N n a θ :=
  mul_nonneg ENNReal.toReal_nonneg (minorProduct_nonneg _ _ _)

theorem boxMajorWeight_factor (K d N n : ℕ) (a : SimplexEdge K → ZMod (n+1)) (θ : SimplexEdge K → ℝ) :
    (majorParameter N n θ)^(minorGamma K d) * boxMajorWeight K d N n a θ =
    (((n:ℝ)+1)^(minorGamma K d) * edgeNumerator d a) * archMass K d N (2*N) θ := by
  unfold boxMajorWeight majorParameter archMass
  rw [Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem continuous_major_weight (hK : 2 ≤ K) (hd : 4*K+4 ≤ d)
    (N n : ℕ) (a : SimplexEdge K → ZMod (n+1)) :
    Continuous (fun θ => (majorParameter N n θ)^(minorGamma K d) * boxMajorWeight K d N n a θ) := by
  simp_rw [boxMajorWeight_factor]
  exact continuous_const.mul (continuous_archMass _ _ hK hd)

theorem boxMajorWeight_sum_eq (K d N n : ℕ) (r : ℝ) :
    (∑ a ∈ primitiveNumerators (SimplexEdge K) n, ∫ θ in angleBox r,
      (majorParameter N n θ)^(minorGamma K d) * boxMajorWeight K d N n a θ) =
    ((n:ℝ)+1)^(minorGamma K d) * edgeNumeratorSum K d n *
      ∫ θ in angleBox r, archMass K d N (2*N) θ := by
  simp_rw [boxMajorWeight_factor,integral_const_mul]
  rw [← sum_mul,← mul_sum]
  rfl

theorem weighted_major_moment (model : BalancedMatrixBound K) (hK : 2 ≤ K) (hd : 4*K+4 ≤ d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 0 < N → ∀ (S : Finset ℕ) (r : ℕ → ℝ),
    (∀ n ∈ S, 0 ≤ r n ∧ r n ≤ 1/(8*((2*N:ℕ):ℝ))) →
    (∑ n ∈ S, ∑ a ∈ primitiveNumerators (SimplexEdge K) n, ∫ θ in angleBox (r n),
      (majorParameter N n θ)^(minorGamma K d) * boxMajorWeight K d N n a θ) ≤
        M*((N:ℝ)^(2*K.choose 2))⁻¹ := by
  obtain ⟨A,hA,hcount⟩ := model
  obtain ⟨B,hB,hnum⟩ := weighted_primitive_sum hK hd
  have ha := archConstant_nonneg K d hA.le
  refine ⟨B * archConstant K d A,mul_nonneg hB ha,?_⟩
  intro N hN S r hr
  have : NeZero (2*N) := ⟨by omega⟩
  let U := archConstant K d A * ((N:ℝ)^(2*K.choose 2))⁻¹
  have hu : 0 ≤ U := mul_nonneg ha (by positivity)
  simp_rw [boxMajorWeight_sum_eq]
  calc
    _ ≤ ∑ n ∈ S, ((n:ℝ)+1)^(minorGamma K d) * edgeNumeratorSum K d n * U := by
      apply sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (edgeNumeratorSum_nonneg _ _ _))
      apply (major_arch_integral hK hd hA.le (by omega : N ≤ 2*N)
        (hcount (2*N) (by omega)) (hr n hn).1 (hr n hn).2).trans
      apply mul_le_mul_of_nonneg_left _ ha
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (by omega : N ≤ 2*N)) _)
    _ = (∑ n ∈ S, ((n:ℝ)+1)^(minorGamma K d) * edgeNumeratorSum K d n) * U :=
      (sum_mul _ _ _).symm
    _ ≤ B * U := mul_le_mul_of_nonneg_right (hnum S) hu
    _ = _ := (mul_assoc _ _ _).symm

end
end LottTheorems.Simplex
