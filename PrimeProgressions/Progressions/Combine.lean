import Progressions.Inputs
open Filter
noncomputable section
namespace Progressions.Reference
open Progressions.Dual Progressions.Repair Progressions.Forms

/-- Choose the PET dimensions, then the repetition number, then a
single sieve exponent and the logarithmic scales for all accuracies. -/
theorem combine {d k : ℕ} {P : Family d k} {T : Finset ℕ}
    {w ε : ℝ} {χ : ℝ → ℝ} (hd : 0 < d) (hp : generalPosition P)
    (hw : 0 < w) (hw' : w ≤ 1) (he : 0 < ε) (hc : Cutoff χ)
    (hK : KKL) (hP : PETBound P T w χ)
    (hF : Rectangles d T w χ (full d T)) : Input P T w ε := by
  obtain ⟨m,s,C,hm,hs,p,hp₀,hpet⟩ := hP
  obtain ⟨t,ht,hkk⟩ := hK d m s hd hm hs
  obtain ⟨z,hz,hforms⟩ := hF m s C t hm hs ht
  obtain ⟨u,hu,hu'⟩ := exists_between (show 0 < min (ε/2) (min p z) by positivity)
  obtain ⟨huε,hup,huz⟩ := (lt_min_iff.mp hu').imp_right (fun h => lt_min_iff.mp h)
  obtain ⟨h,hh,hpet',hf⟩ :=
    ((eventually_ge_atTop 2).and ((hpet u hu hup).and (hforms u hu huz))).exists
  have hh' : 0 < h := by omega
  refine ⟨h,hh',u,hu,huε,χ,hc,s,s*t,hs,?_⟩
  intro τ hτ
  obtain ⟨θ,hθ,hv⟩ := hpet' τ hτ
  refine ⟨θ,hθ,?_⟩
  intro a ha
  obtain ⟨κ,hκ,hbound⟩ := hkk a ha
  refine ⟨κ,hκ,?_⟩
  intro γ hg
  filter_upwards [hv,hf γ hg,(limits_grow hw hw' hh').eventually hbound,
    (size_large hw hw').eventually (interval_room hh),room hw hw' m C h,
    (limits_grow hw hw' hh').eventually (eventually_gt_atTop 0)]
    with X hv' hf' hk' hi hroom hH
  intro inst b hb
  obtain ⟨Q,hQ,hne,hsmall,hvon⟩ := hv' b hb
  have hW : 0 < modulus w X := primorial_pos _
  have hgood := hQ.eligible hp hW hne hsmall
  obtain ⟨μ,hμ⟩ := hgood.select
  have hk := hk' _ _ _ (pow_pos hW C) hi hroom Q μ hgood hμ
  obtain ⟨hmix,horig⟩ := hf' b hb Q μ hgood hμ
  let _ : NeZero (stepLimit h (size w X)) := ⟨hH.ne'⟩
  exact ⟨Fin m → Fin (stepLimit h (size w X)),inferInstance,inferInstance,
    variableBox (size w X) (stepLimit h (size w X)) m Q,fixedBox (size w X) t Q μ,
    hk,hmix,horig,hvon⟩

end Progressions.Reference
