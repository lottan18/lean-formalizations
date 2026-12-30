import Squares.UpperError
import Squares.UpperParameters
import Squares.Asymptotic

/-!
# The upper bound and the square-difference corollary

The eventual parameter inequalities are applied to the explicit Gaussian and
Möbius construction. All approximation, positivity and normalization conditions
are proved in the imported modules; no witness-existence hypothesis is assumed.
-/

noncomputable section
open Filter
open scoped Topology

namespace Squares

open UpperConstruction UpperParameters UpperAsymptotic UpperError

/-- For each admissible fixed arithmetic parameter, the construction proves
the claimed asymptotic upper bound. -/
theorem upperBoundClaim_of_parameter {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1/2)
    (hcsmall : 3*PrimeEstimates.primeConstant*c ≤ 1)
    (hcsector : 6*Real.sqrt 2*PrimeEstimates.primeConstant*c ≤ 1/2) : UpperBoundClaim := by
  let d := c/16
  have hd : 0 < d := div_pos hc (by norm_num)
  have hheight := height_tendsto.comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ N : ℕ in atTop, ∃ a₀ : ℝ, ∃ a : ℕ → ℝ,
      IsSquareWitness (Nat.sqrt N) a₀ a ∧ 0 ≤ a₀ ∧
        a₀ ≤ Real.exp (-(d/8)*decayScale N) := by
    filter_upwards [hheight.eventually_ge_atTop 2,
      hheight.eventually (tendsto_parameterY.eventually_gt_atTop 1),
      hheight.eventually (eventually_major_arc hc hc1 hcsmall hcsector),
      analyticError_le_half_main_eventually,
      witness_error_le_eventually hd,
      exponential_rate_transfer hd (by norm_num : (0 : ℝ) < 3)]
      with N hH hY hmajor hsmall hanalytic htransfer
    let H := height N
    let V := dilationCutoff H
    let b := ArithmeticWeights.averagedWeight c (parameterY H)
    let δ := Real.exp (-d*scale H)
    have hV : 1 ≤ V := by
      apply (Nat.one_le_floor_iff _).2
      exact Real.one_le_rpow ((by norm_num : (1 : ℝ) ≤ 2).trans hH) (by norm_num)
    have hb1 : b 1 = 1 := ArithmeticWeights.averagedWeight_one hc hY
    have hb : ∀ n ∈ Finset.Icc 1 V, |b n| ≤ 1 := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hh := ArithmeticWeights.averagedWeight_bounds hc hY hn0
      exact (abs_of_pos hh.1).trans_le hh.2
    obtain ⟨a₀, a, hw, ha0, ha⟩ := finite_witness V N b hV hb1 hb hH
      (Real.exp_pos _).le hmajor hsmall
    refine ⟨a₀, a, hw, ha0, ha.trans ?_⟩
    calc
      (2/Real.sqrt Real.pi)*(analyticError V H N/H)+2*δ ≤ 3*Real.exp (-d*scale H) := by
        dsimp [V, H, δ]
        linarith [hanalytic]
      _ ≤ _ := htransfer
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hevent
  exact ⟨d/8, div_pos hd (by norm_num), N₀, hN₀⟩

/-- Theorem 1.1: there are nonnegative normalized square-frequency
polynomials whose constant term decays at the claimed stretched exponential rate. -/
theorem upperBoundClaim : UpperBoundClaim := by
  obtain ⟨hc, hc1, hcsmall, hcsector⟩ := arithmeticConstant_bounds
  exact upperBoundClaim_of_parameter hc hc1 hcsmall hcsector

/-- Corollary 1.2: the quantitative square-difference-free bound. -/
theorem sarkozyClaim : SarkozyClaim := upperBoundClaim_implies_sarkozyClaim upperBoundClaim

end Squares
