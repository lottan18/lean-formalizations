import LottTheorems.Simplex.RealChartData
import LottTheorems.Simplex.AnalyticEdgeEquiv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Extend linear coordinates on the kernel of a surjective derivative.
The resulting square system maps each neighborhood of the reference point
onto a neighborhood of the corresponding pair of target values. -/
namespace LottTheorems.Simplex.RealChart
noncomputable section
open Filter
open scoped Topology
variable {K d : ℕ}

theorem augment {D : RealVertices K d →L[ℝ] SimplexEdge K → ℝ}
    (hs : Function.Surjective D) :
    ∃ P : RealVertices K d →L[ℝ] FreeCoordinates K d, Function.Surjective (D.prod P) := by
  let L := D.toLinearMap
  have hr : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hs
  have hN : Fintype.card (SimplexEdge K) = K.choose 2 := by
    rw [← Fintype.card_congr (simplexEdgeEnumeration K), Fintype.card_fin]
  have hn : Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ (FreeCoordinates K d) := by
    have h := L.finrank_range_add_finrank_ker
    rw [hr, finrank_top, Module.finrank_pi, hN] at h
    have hx : Module.finrank ℝ (RealVertices K d) = K*d := by
      rw [Module.finrank_pi_fintype]
      simp
    rw [hx] at h
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hn
  obtain ⟨p,hp⟩ := LinearMap.exists_extend e.toLinearMap
  refine ⟨LinearMap.toContinuousLinearMap p,?_⟩
  rintro ⟨b,w⟩
  obtain ⟨u,hu⟩ := hs b
  let v := e.symm (w - p u)
  have hv : D v = 0 := v.property
  have he : p v = w - p u := by
    have h : p v = e v := DFunLike.congr_fun hp v
    exact h.trans (e.apply_symm_apply _)
  refine ⟨u + v,?_⟩
  change (D (u + v), p (u + v)) = (b,w)
  simp only [map_add,hu,hv,add_zero,he,add_sub_cancel]

theorem covers {x : RealVertices K d} {D : RealVertices K d →L[ℝ] SimplexEdge K → ℝ}
    (hf : HasStrictFDerivAt realDistances D x) (hs : Function.Surjective D) :
    ∃ P : RealVertices K d →L[ℝ] FreeCoordinates K d, ∃ δ : ℝ, 0 < δ ∧
    ∀ b : SimplexEdge K → ℝ, ‖b - realDistances x‖ ≤ δ →
    ∀ w : FreeCoordinates K d, ‖w‖ ≤ δ →
    ∃ z : RealVertices K d, ‖z - x‖ ≤ 1/8 ∧ realDistances z = b ∧ P z = P x + w := by
  obtain ⟨P,hP⟩ := augment hs
  let F (z : RealVertices K d) := (realDistances z, P z)
  have hop : Filter.map F (𝓝 x) = 𝓝 (F x) :=
    (hf.prodMk P.hasStrictFDerivAt).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hP)
  have him : F '' Metric.closedBall x (1/8) ∈ 𝓝 (F x) := by
    rw [← hop]
    exact Filter.image_mem_map (Metric.closedBall_mem_nhds _ (by norm_num))
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp him
  refine ⟨P,δ,hδ,?_⟩
  intro b hb w hw
  have hmem : (b,P x+w) ∈ Metric.closedBall (F x) δ := by
    rw [Metric.mem_closedBall,dist_eq_norm,Prod.norm_def]
    simpa [F] using And.intro hb hw
  obtain ⟨z,hz,heq⟩ := hsub hmem
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  exact ⟨z,hz,congrArg Prod.fst heq,congrArg Prod.snd heq⟩
end
end LottTheorems.Simplex.RealChart
