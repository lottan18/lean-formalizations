import SimplexDensity.LatticeFlagMean
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries

/-!
# Kim's flag mean-value constants

These are the numerical constants in the cited mean-value theorem, including
the convention ζ(1)=1. The mean identity itself remains an explicit hypothesis.
-/

noncomputable section
open scoped BigOperators
open Module MeasureTheory
open SimplexDensity.LatticeGeometry

namespace SimplexDensity.LatticeCount

def kimUnitBallVolume (i : ℕ) : ℝ :=
  Real.pi ^ ((i : ℝ) / 2) / Real.Gamma (1 + (i : ℝ) / 2)

theorem kimUnitBallVolume_pos (i : ℕ) : 0 < kimUnitBallVolume i := by
  unfold kimUnitBallVolume
  positivity

theorem kimUnitBallVolume_eq (i : ℕ) : kimUnitBallVolume i = ballVolumeFactor i := by
  rw [kimUnitBallVolume, Real.rpow_div_two_eq_sqrt _ Real.pi_nonneg, Real.rpow_natCast]
  unfold ballVolumeFactor
  rw [add_comm (1 : ℝ), max_eq_left]
  positivity

def kimZeta (i : ℕ) : ℝ := if i = 1 then 1 else ∑' m : ℕ, 1 / (m : ℝ) ^ i

theorem kimZeta_one : kimZeta 1 = 1 := by simp [kimZeta]

theorem kimZeta_nonneg (i : ℕ) : 0 ≤ kimZeta i := by
  unfold kimZeta
  split
  · positivity
  · exact tsum_nonneg (fun _ => by positivity)

theorem kimZeta_eq_riemannZeta {i : ℕ} (hi : 1 < i) :
    (kimZeta i : ℂ) = riemannZeta i := by
  rw [kimZeta, if_neg (by omega), zeta_nat_eq_tsum_of_gt_one hi, Complex.ofReal_tsum]
  apply tsum_congr
  intro m
  push_cast
  rfl

theorem one_le_kimZeta {i : ℕ} (hi : 1 ≤ i) : 1 ≤ kimZeta i := by
  by_cases h : i = 1
  · simp [h, kimZeta_one]
  rw [kimZeta, if_neg h]
  have hs := Real.summable_one_div_nat_pow.mpr (by omega : 1 < i)
  simpa using hs.le_tsum 1 (fun _ _ => by positivity)

def kimLatticeCoefficient (n d : ℕ) : ℝ :=
  (1 / (n : ℝ)) * (Nat.choose n d : ℝ) *
    ∏ i ∈ Finset.Icc 1 d,
      (kimUnitBallVolume (n - i + 1) * kimZeta i) /
        (kimUnitBallVolume i * kimZeta (n - i + 1))

theorem kimLatticeCoefficient_nonneg (n d : ℕ) : 0 ≤ kimLatticeCoefficient n d := by
  unfold kimLatticeCoefficient
  apply mul_nonneg (by positivity)
  apply Finset.prod_nonneg
  intro i hi
  exact div_nonneg
    (mul_nonneg (kimUnitBallVolume_pos _).le (kimZeta_nonneg _))
    (mul_nonneg (kimUnitBallVolume_pos _).le (kimZeta_nonneg _))

theorem kimLatticeCoefficient_pos {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) :
    0 < kimLatticeCoefficient n d := by
  unfold kimLatticeCoefficient
  apply mul_pos
  · apply mul_pos (by positivity)
    exact_mod_cast Nat.choose_pos hd
  · apply Finset.prod_pos
    intro i hi
    obtain ⟨hi, hid⟩ := Finset.mem_Icc.mp hi
    have hzi : 0 < kimZeta i := lt_of_lt_of_le zero_lt_one (one_le_kimZeta hi)
    have hzn : 0 < kimZeta (n - i + 1) :=
      lt_of_lt_of_le zero_lt_one (one_le_kimZeta (by omega))
    exact div_pos (mul_pos (kimUnitBallVolume_pos _) hzi)
      (mul_pos (kimUnitBallVolume_pos _) hzn)

def kimTwoFlagCoefficient (n d₁ d₂ : ℕ) : ℝ :=
  kimLatticeCoefficient n d₁ * ((n : ℝ) / (d₂ : ℝ)) *
    kimLatticeCoefficient (n - d₁) (d₂ - d₁)

theorem kimTwoFlagCoefficient_nonneg (n d₁ d₂ : ℕ) :
    0 ≤ kimTwoFlagCoefficient n d₁ d₂ := by
  exact mul_nonneg
    (mul_nonneg (kimLatticeCoefficient_nonneg _ _) (by positivity))
    (kimLatticeCoefficient_nonneg _ _)

theorem kimTwoFlagCoefficient_pos {n d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂ : d₂ < n) :
    0 < kimTwoFlagCoefficient n d₁ d₂ := by
  unfold kimTwoFlagCoefficient
  apply mul_pos
  · apply mul_pos (kimLatticeCoefficient_pos (by omega) (by omega))
    exact div_pos (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast (show 0 < d₂ by omega))
  · exact kimLatticeCoefficient_pos (by omega) (by omega)

/-- The numerical two-step identity with Kim's exact coefficient. This
predicate alone does not assert that `μ` is Haar measure on a lattice space. -/
def KimTwoStepFlagMean {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) (frame : X → Ambient n ≃L[ℝ] Ambient n) (d₁ d₂ : ℕ) : Prop :=
  TwoStepFlagMean μ frame d₁ d₂ (kimTwoFlagCoefficient n d₁ d₂)

theorem matrixLatticeEstimates_of_Kim_mean {X : Type*} [MeasurableSpace X] {n s t : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (frame : X → Ambient n ≃L[ℝ] Ambient n)
    (hmeas : Measurable (fun x => ‖(frame x).toContinuousLinearMap‖))
    (hmean : ∀ r u, 0 < r → r ≤ s → 0 < u → u ≤ t →
      KimTwoStepFlagMean μ frame r (n - u)) :
    Nonempty (MatrixLatticeEstimates n s t) :=
  matrixLatticeEstimates_of_mean μ hμ frame hmeas (kimTwoFlagCoefficient n)
    (kimTwoFlagCoefficient_nonneg n) hmean

/-- A precise sufficient consequence of Kim's theorem on the normalized Haar
space of unimodular lattices, after choosing measurable determinant-one frames.
Construction of that Haar model and proof of its means remain external
obligations. This record does not claim those obligations have been solved. -/
structure KimMeanModel (n : ℕ) where
  Space : Type
  measurableSpace : MeasurableSpace Space
  measure : @Measure Space measurableSpace
  probability : @IsProbabilityMeasure Space measurableSpace measure
  frame : Space → Ambient n ≃L[ℝ] Ambient n
  frame_det_one : ∀ x, (frame x).toLinearMap.det = 1
  frame_norm_measurable : @Measurable Space ℝ measurableSpace inferInstance
    (fun x => ‖(frame x).toContinuousLinearMap‖)
  mean : ∀ d₁ d₂ : ℕ, 0 < d₁ → d₁ < d₂ → d₂ < n →
    @KimTwoStepFlagMean Space measurableSpace n measure frame d₁ d₂

/-- Only the valid strict two-step flag types are requested from Kim's model.
The hypotheses of the matrix count imply all of those rank conditions. -/
theorem KimMeanModel.matrixLatticeEstimates {n s t : ℕ} (M : KimMeanModel n)
    (hn : s + t < n) : Nonempty (MatrixLatticeEstimates n s t) := by
  let : MeasurableSpace M.Space := M.measurableSpace
  let : IsProbabilityMeasure M.measure := M.probability
  have hμ : M.measure ≠ 0 := by
    intro h
    have hmass := measure_univ (μ := M.measure)
    simp [h] at hmass
  apply matrixLatticeEstimates_of_Kim_mean M.measure hμ M.frame M.frame_norm_measurable
  intro r u hr hrs hu hut
  exact M.mean r (n - u) hr (by omega) (by omega)

end SimplexDensity.LatticeCount
