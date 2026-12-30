import Maynard.Count
import PrimeGapsTheory.Variational.MkApprox
import PrimeGapsTheory.Endgame.MainProp
import PrimeGapsTheory.NumberTheory.Compatibility

/-! Ordinary Maynard weights for arbitrarily many simultaneous primes.
The level 1/4 suffices here. The fifty-tuple uses the enlarged support
and its separate numerical certificate. -/
open Filter Finset Real PrimeGaps MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace Progressions.Twins
variable {k m : ℕ} {h : Fin k → ℕ}

theorem count_of_variational (hv : BombieriVinogradov)
    (hk : 2 ≤ k) (hadm : GPYSieveS1.IsAdmissible h)
    (hM : 8*((m:ℝ)+1) < PrimeGaps.M k) :
    ∃ ε : ℝ, 0 < ε ∧ Count (univ.image h) m ε := by
  let θ : ℝ := 1/4
  let ρ : ℝ := (m:ℝ)+1
  have hθ : θ ∈ Set.Ioo (0:ℝ) 1 := by unfold θ; norm_num
  have hθ' : θ < 1/2 := by unfold θ; norm_num
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨F,hF,hFs,hmem,hpos,δ,hd,hwit⟩ :=
    maynard_smooth_witness_ineq k hk θ hθ (θ*PrimeGaps.M k/2-ρ)
      (by unfold θ ρ; linarith) ρ (by ring)
  have hs := (subset_tsupport F).trans hFs
  have hj : 0 ≤ ∑ i, PrimeGaps.J i (hmem.toLp F) :=
    sum_nonneg fun _ _ => J_nonneg
  have hd' : δ < θ/2 := by
    by_contra! hn
    exact (mul_pos hρ hpos).not_ge (hwit.le.trans
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hj))
  let a := θ/2-δ
  have ha : 0 < a := sub_pos.mpr hd'
  have ha' : a < 1/2 := by unfold a; linarith
  let c := a * (∑ i, PrimeGaps.J i (hmem.toLp F)) - ρ * ‖hmem.toLp F‖^2
  have hc : 0 < c := sub_pos.mpr hwit
  obtain ⟨e,he,N₀,heN⟩ := PrimeGaps.MainProp.lem_S_asymptotic hk h hadm F hF hs
    θ δ hθ.1 hθ' hd hd' ρ hρ (hv.hasLevelOfDistribution hθ')
  apply count_of_margin hk hadm ha ha' (show 0 < c/2 * a^k by positivity) hF hs
  filter_upwards [he.eventually_lt_const (half_pos hc),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N₀),
    eventually_ge_atTop 2] with N hsmall hn hN
  intro v hv
  let scale := mainScale k N ((N:ℝ)^a) (sieveModulus N)
  let u := S₁ h (coeffs N a F) N v
  let z := S₂ h (coeffs N a F) N v
  have hb : |(z - ρ*u) - scale*c| ≤ e N * scale := heN N hn v hv
  have hu : 0 ≤ u := sum_nonneg fun _ _ => sq_nonneg _
  have heq : scale = a^k * massScale k (sieveModulus N) N := by
    unfold scale mainScale massScale L
    rw [log_rpow (by positivity),mul_pow,mul_pow,div_pow,pow_succ]
    ring
  have hp : 0 ≤ scale := heq.symm ▸
    mul_nonneg (pow_nonneg ha.le _) (massScale_pos k W_pos hN).le
  have her := mul_le_mul_of_nonneg_right hsmall.le hp
  have hl := (abs_le.mp hb).1
  rw [mul_assoc,← heq]
  change c/2 * scale ≤ z - m*u
  unfold ρ at hl
  linarith

end Progressions.Twins
