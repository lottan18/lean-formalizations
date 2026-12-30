import LottTheorems.Simplex.AnalyticMinorCut
import LottTheorems.Simplex.ScaleRepresentatives

/-! # Integrating the one-edge saving over the genuine torus minor arcs -/

namespace LottTheorems.Simplex
open Finset MeasureTheory
open scoped ENNReal

noncomputable def edgeRepresentative (x : UnitAddCircle) : ℝ := AddCircle.equivIco 1 0 x

/-- The minor-arc cut-moment inequality prior to substituting (7.5).
All integrations take place on the simplex edge torus in the Fourier
representation of the configuration count. -/
theorem minor_arc_cut_integral {K L P : ℕ} (idx : Fin L ≃ SimplexEdge K)
    {J : Type*} [Fintype J] [DecidableEq J] {Q R : ℝ}
    (hL : 0 < L) (hQ : 2 ≤ Q) (hQR : Q ≤ R) (hRP : R ≤ (P:ℝ))
    (A : Fin L → Finset J) (w : J → ℝ) (m : UnitAddTorus (SimplexEdge K) → J → ℝ)
    (γ τ b : ℝ) (hw : ∀ j, 0 ≤ w j) (hcover : ∀ e, ∑ j ∈ A e, w j = 1)
    (hm0 : ∀ β j, 0 ≤ m β j) (hm1 : ∀ β j, m β j ≤ 1)
    (hc : ∀ β e j, j ∈ A e → m β j ≤
      cutOpNorm (oneEdgeKernel P (-2*edgeRepresentative (β (idx e)))) / P)
    (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hτ : b+2*γ ≤ 2*τ) :
    (∫⁻ β in (torusMajorArcs (K := K) Q R)ᶜ, ENNReal.ofReal (∏ j, (m β j)^(2*τ*w j))) ≤
      ENNReal.ofReal ((40:ℝ)^γ * Q^(-(γ/L))) *
        ∫⁻ β, ENNReal.ofReal (∏ j, (m β j)^(b*w j)) := by
  let c := (40:ℝ)^γ * Q^(-(γ/L))
  have hq : 0 < Q := by linarith
  have hcn : 0 ≤ c := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hq.le _)
  let g (β : UnitAddTorus (SimplexEdge K)) := ENNReal.ofReal (∏ j, (m β j)^(b*w j))
  have hpt (β : UnitAddTorus (SimplexEdge K)) (hβ : β ∈ (torusMajorArcs Q R)ᶜ) :
      ENNReal.ofReal (∏ j, (m β j)^(2*τ*w j)) ≤ ENNReal.ofReal c * g β := by
    let r (e : Fin L) := edgeRepresentative (β (idx e))
    have hr : (fun e ↦ (r (idx.symm e) : UnitAddCircle)) = β := by
      funext e
      simp only [r,idx.apply_symm_apply, edgeRepresentative, AddCircle.coe_equivIco]
    have hn : ¬JointMajorArc Q R r := by
      intro h
      apply hβ
      rw [← hr]
      exact (mem_torusMajorArcs_iff_jointMajorArc idx r Q R).mpr h
    simpa only [c,g,ENNReal.ofReal_mul hcn] using ENNReal.ofReal_le_ofReal
      (minor_cut_product_saving r hL hQ hQR hRP hn A w (m β) γ τ b hw hcover (hm0 β) (hm1 β)
        (hc β) hγ hb hτ)
  calc
    _ ≤ ∫⁻ β in (torusMajorArcs Q R)ᶜ, ENNReal.ofReal c * g β :=
      setLIntegral_mono' (measurableSet_torusMajorArcs Q R).compl hpt
    _ ≤ ∫⁻ β, ENNReal.ofReal c * g β := lintegral_mono' Measure.restrict_le_self (fun _ ↦ le_rfl)
    _ = _ := lintegral_const_mul' _ g ENNReal.ofReal_ne_top

end LottTheorems.Simplex
