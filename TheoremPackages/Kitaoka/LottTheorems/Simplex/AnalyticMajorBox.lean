import LottTheorems.Simplex.AnalyticDecay
import LottTheorems.Simplex.AnalyticExtraction
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! The weighted archimedean integral in the proof of Lemma 8.6, with the
actual Euclidean displacement box and Haar integral on the unit torus. -/
namespace LottTheorems.Simplex
open Finset MeasureTheory Set
open scoped ENNReal

/-- Multiply the extracted crossing-edge factor by the archimedean weight.
The coordinate of maximal displacement is chosen from the actual edge set. -/
theorem major_cut_product_weight {E J : Type*} [Fintype E] [Nonempty E] [Fintype J] [DecidableEq J]
    {P : ℕ} (hP : 0 < P) (θ : E → ℝ) (hθ : ‖θ‖ ≤ 1/(8*(P:ℝ)))
    (A : E → Finset J) (w m : J → ℝ) (γ τ b : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hcover : ∀ e, ∑ j ∈ A e, w j = 1)
    (hm0 : ∀ j, 0 ≤ m j) (hm1 : ∀ j, m j ≤ 1)
    (hc : ∀ e j, j ∈ A e → m j ≤ cutOpNorm (oneEdgeKernel P (-2*θ e)) / P)
    (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hτ : b + 2*γ ≤ 2*τ) :
    (1+(P:ℝ)^2*‖θ‖)^γ * ∏ j, (m j)^(2*τ*w j) ≤
      (2:ℝ)^γ * ∏ j, (m j)^(b*w j) := by
  classical
  obtain ⟨e,_,hmax⟩ := univ.exists_max_image (fun i => |θ i|) univ_nonempty
  have he : ‖θ‖ = |θ e| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i =>
      (Real.norm_eq_abs _).trans_le (hmax i (mem_univ _)))
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm θ e)
  let u := cutOpNorm (oneEdgeKernel P (-2*θ e)) / P
  let B := 1+(P:ℝ)^2*‖θ‖
  have hB : 0 < B := by dsimp [B]; positivity
  have hu : 0 ≤ u := div_nonneg (cutOpNorm_nonneg _) (Nat.cast_nonneg _)
  have hd : u^2 ≤ 2/B := by
    simpa only [u,B,he] using major_edge_decay hP (he ▸ hθ)
  have hpow : B^γ * u^(2*γ) ≤ (2:ℝ)^γ := calc
    _ = (u^2 * B)^γ := by rw [Real.mul_rpow (sq_nonneg _) hB.le,Real.rpow_mul hu,Real.rpow_two,mul_comm]
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) hB.le) ((le_div_iff₀ hB).mp hd) hγ
  change B^γ * _ ≤ _
  calc
    _ ≤ B^γ * (u^(2*γ) * ∏ j, (m j)^(b*w j)) :=
      mul_le_mul_of_nonneg_left (extract_fractional_cut_edge (A e) w m u γ τ b hw (hcover e)
        hm0 hm1 hu (hc e) hγ hb hτ) (Real.rpow_nonneg hB.le _)
    _ = (B^γ * u^(2*γ)) * ∏ j, (m j)^(b*w j) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (prod_nonneg fun j _ => Real.rpow_nonneg (hm0 j) _)

/-- Integrating the weighted real displacement box costs at most 2^γ times
the full residual torus moment. This is the archimedean half of (8.28). -/
theorem weighted_displacement_integral_le_torus {E J : Type*} [Fintype E] [Nonempty E]
    [Fintype J] [DecidableEq J] {P : ℕ} (hP : 0 < P)
    (A : E → Finset J) (w : J → ℝ) (m : UnitAddTorus E → J → ℝ) (γ τ b : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hcover : ∀ e, ∑ j ∈ A e, w j = 1)
    (hm0 : ∀ β j, 0 ≤ m β j) (hm1 : ∀ β j, m β j ≤ 1)
    (hc : ∀ θ : E → ℝ, ∀ e j, j ∈ A e → m (fun i => (θ i : UnitAddCircle)) j ≤
      cutOpNorm (oneEdgeKernel P (-2*θ e)) / P)
    (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hτ : b + 2*γ ≤ 2*τ) :
    (∫⁻ θ : E → ℝ in {θ | ‖θ‖ ≤ 1/(8*(P:ℝ))},
      ENNReal.ofReal ((1+(P:ℝ)^2*‖θ‖)^γ * ∏ j,(m (fun i => (θ i : UnitAddCircle)) j)^(2*τ*w j))) ≤
      ENNReal.ofReal ((2:ℝ)^γ) *
        ∫⁻ β : UnitAddTorus E, ENNReal.ofReal (∏ j, (m β j)^(b*w j)) := by
  let g (β : UnitAddTorus E) := ENNReal.ofReal (∏ j, (m β j)^(b*w j))
  let D := {θ : E → ℝ | ‖θ‖ ≤ 1/(8*(P:ℝ))}
  let π (θ : E → ℝ) (i : E) := (θ i : UnitAddCircle)
  have hD : MeasurableSet D := (isClosed_le continuous_norm continuous_const).measurableSet
  have hsmall : 1/(8*(P:ℝ)) < 1/2 := by
    have hN : 1 ≤ (P:ℝ) := by exact_mod_cast hP
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsub : D ⊆ {θ : E → ℝ | ∀ i, θ i ∈ Set.Ioc (-(1/2)) (-(1/2)+1)} := by
    intro θ h i
    have hi : |θ i| < 1/2 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm θ i).trans_lt (h.trans_lt hsmall)
    obtain ⟨hl,hu⟩ := abs_lt.mp hi
    exact ⟨hl, by linarith⟩
  calc
    _ ≤ ∫⁻ θ in D, ENNReal.ofReal ((2:ℝ)^γ) * g (π θ) := by
      apply setLIntegral_mono' hD
      intro θ hθ
      simpa only [g,π,ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) _)] using
        ENNReal.ofReal_le_ofReal (major_cut_product_weight hP θ hθ A w (m (π θ)) γ τ b
          hw hcover (hm0 _) (hm1 _) (hc θ) hγ hb hτ)
    _ = ENNReal.ofReal ((2:ℝ)^γ) * ∫⁻ θ in D, g (π θ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
      apply mul_le_mul_right
      change _ ≤ ∫⁻ β, g β
      have heq : (volume : Measure (UnitAddTorus E)) =
          Measure.pi (fun _ => AddCircle.haarAddCircle) := by
        change Measure.pi (fun _ : E => (volume : Measure UnitAddCircle)) = _
        rw [show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle by
          simpa using AddCircle.volume_eq_smul_haarAddCircle (T := 1)]
      rw [heq]
      refine le_trans ?_ (UnitAddTorus.lintegral_preimage g (fun _ => -(1/2))).symm.le
      exact lintegral_mono_set (f := fun θ => g (π θ)) hsub

end LottTheorems.Simplex
