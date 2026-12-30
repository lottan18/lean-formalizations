import Squares.LowerMeasure
import Squares.Statements
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! # Asymptotic parameters for the lower bound -/

noncomputable section
open Filter
open scoped Topology

namespace Squares.LowerAsymptotic

theorem primeCutoff_tendsto_atTop :
    Tendsto (fun X : ℕ => LowerAnalytic.primeCutoff (X : ℝ)) atTop atTop := by
  have hratio : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      exact div_pos (Real.log_pos ht) (by linarith)
  have hinv : Tendsto (fun t : ℝ => t / Real.log t) atTop atTop := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hratio
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [LowerAnalytic.primeCutoff, Function.comp_def, mul_div_assoc] using
    (hinv.comp hlog).const_mul_atTop (by norm_num : (0 : ℝ) < 4)

theorem loglog_tendsto_atTop :
    Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem decayScale_mono {X N : ℕ} (hX : 2 ≤ X) (hXN : X ≤ N)
    (hB : 0 ≤ Real.log (Real.log (X : ℝ))) :
    decayScale X ≤ decayScale N := by
  have hXreal : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < X)
    (show (X : ℝ) ≤ N by exact_mod_cast hXN)
  have hloglog := Real.log_le_log hL hlog
  unfold decayScale
  exact Real.sqrt_le_sqrt (mul_le_mul hlog hloglog hB (hL.le.trans hlog))

/-- The weaker estimate `theta(y) ≥ y/4` follows from `theta(y) ~ y/2`. -/
theorem eventual_quarter_bound {theta : ℝ → ℝ}
    (h : Asymptotics.IsEquivalent atTop theta (fun y : ℝ => y / 2)) :
    ∀ᶠ y : ℝ in atTop, y / 4 ≤ theta y := by
  obtain ⟨f, hf, heq⟩ := h.exists_eq_mul
  have hhalf : ∀ᶠ y in atTop, (1 / 2 : ℝ) ≤ f y :=
    (hf.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  filter_upwards [heq, hhalf, eventually_ge_atTop (0 : ℝ)] with y heq hhalf hy
  simp only [Pi.mul_apply] at heq
  rw [heq]
  nlinarith

/-- Passing from a cutoff in square roots to the manuscript's integer scale
only makes the asserted exponential lower bound weaker. -/
theorem lowerBoundClaim_of_eventual_witness_bound
    (h : ∀ᶠ X : ℕ in atTop, ∀ a₀ : ℝ, ∀ a : ℕ → ℝ,
      IsSquareWitness X a₀ a →
      Real.exp (-LowerAnalytic.lowerConstant * decayScale X) ≤ a₀) : LowerBoundClaim := by
  have hlarge : ∀ᶠ X : ℕ in atTop,
      2 ≤ X ∧ 1 ≤ Real.log (Real.log (X : ℝ)) ∧
      ∀ a₀ : ℝ, ∀ a : ℕ → ℝ, IsSquareWitness X a₀ a →
        Real.exp (-LowerAnalytic.lowerConstant * decayScale X) ≤ a₀ := by
    filter_upwards [h, eventually_ge_atTop 2,
      loglog_tendsto_atTop.eventually_ge_atTop 1] with X hX h2 hlog
    exact ⟨h2, hlog, hX⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hlarge
  refine ⟨LowerAnalytic.lowerConstant, LowerAnalytic.lowerConstant_pos, X₀ ^ 2, ?_⟩
  intro N hN a₀ a hP
  have hroot : X₀ ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hN
  obtain ⟨hX, hB, hbound⟩ := hX₀ (Nat.sqrt N) hroot
  apply (Real.exp_le_exp.mpr ?_).trans (hbound a₀ a hP)
  exact mul_le_mul_of_nonpos_left
    (decayScale_mono hX (Nat.sqrt_le_self N) (by linarith))
    (neg_nonpos.mpr LowerAnalytic.lowerConstant_pos.le)

end Squares.LowerAsymptotic
