import LottTheorems.Simplex.Corollaries

/-! Additional versions of the simplex conclusions. The continuous result uses
the completion of Lebesgue measure. Similarity can equivalently be expressed
using a positive dilation and an orthogonal map. -/
namespace LottTheorems.Simplex
open MeasureTheory Set
noncomputable section
variable {K d : ℕ} {Δ : Fin K → Point d}

theorem hasSimilarCopy_iff_isometry (hK : 0 < K) (A : Finset (Point d)) :
    HasSimilarCopy Δ A ↔
      ∃ x : Euclid d, ∃ U : Euclid d ≃ₗᵢ[ℝ] Euclid d, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ i, ∃ z ∈ A, latticeVector z = x + ρ • U (latticeVector (Δ i)) := by
  constructor
  · rintro ⟨z,hz,t,ht,he⟩
    let ρ := Real.sqrt t
    have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
    have h (i j : Fin K) : dist (ρ • latticeVector (Δ i)) (ρ • latticeVector (Δ j)) =
        dist (latticeVector (z i)) (latticeVector (z j)) := by
      rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hρ]
      apply (sq_eq_sq₀ (mul_nonneg hρ.le dist_nonneg) dist_nonneg).mp
      rw [mul_pow,latticeVector_dist_sq,Real.sq_sqrt ht.le,latticeVector_dist_sq,he]
    obtain ⟨x,U,hU⟩ := rigidMotion_of_dist_eq _ _ ⟨0,hK⟩ h
    exact ⟨x,U,ρ,hρ,fun i => ⟨z i,hz i,by simpa using (hU i).symm⟩⟩
  · rintro ⟨x,U,ρ,hρ,h⟩
    choose z hz he using h
    refine ⟨z,hz,ρ^2,sq_pos_of_pos hρ,fun i j => ?_⟩
    rw [← latticeVector_dist_sq,he,he,dist_add_left,dist_smul₀,U.isometry.dist_eq,Real.norm_eq_abs,
      abs_of_pos hρ,mul_pow,latticeVector_dist_sq]

theorem measurableSimplex_of_powerSaving (hK : 3 ≤ K)
    (hΔ : Nondegenerate Δ) (h : PowerSaving Δ) :
    ∃ b p : ℝ, 0 < b ∧ 0 < p ∧ ∀ (E : Set (RealPoint d)) (α : ℝ),
      NullMeasurableSet E volume → E ⊆ Icc (0 : RealPoint d) 1 → 0 < α → α ≤ volume.real E →
      ∃ (x : Euclid d) (U : Euclid d ≃ₗᵢ[ℝ] Euclid d) (scale : ℝ),
        b * α^p ≤ scale ∧ ∀ i, WithLp.ofLp (x + scale • U (latticeVector (Δ i))) ∈ E := by
  obtain ⟨b,p,hb,hp,hm⟩ := euclideanSimplex_of_powerSaving hK hΔ h
  refine ⟨b,p,hb,hp,?_⟩
  intro E α hE hbox hα hmass
  obtain ⟨T,hTE,hT,he⟩ := hE.exists_measurable_subset_ae_eq
  obtain ⟨x,U,ρ,hρ,hi⟩ := hm T α hT (hTE.trans hbox) hα (hmass.trans_eq (measureReal_congr he).symm)
  exact ⟨x,U,ρ,hρ,fun i => hTE (hi i)⟩

/-- The equivalent inverse-polynomial density threshold following Corollary 1.2. -/
theorem density_threshold_of_powerSaving (h : PowerSaving Δ) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ (N : ℕ) (A : Finset (Point d)) (α : ℝ),
      0 < N → A ⊆ box d N → 0 < α → α*(N:ℝ)^d ≤ A.card →
      C*α^(-p) ≤ (N:ℝ) → HasSimilarCopy Δ A := by
  obtain ⟨C,c,hC,hc,hm⟩ := h
  refine ⟨(2*C)^c⁻¹,c⁻¹,by positivity,by positivity,?_⟩
  intro N A α hN hA hα hcard hNα
  by_contra hh
  have hn : 0 < (N:ℝ) := by positivity
  have hlow : 2*C/α ≤ (N:ℝ)^c := by
    have ht := Real.rpow_le_rpow (by positivity) hNα hc.le
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hα.le,inv_mul_cancel₀ hc.ne',neg_mul,inv_mul_cancel₀ hc.ne',
      Real.rpow_one,Real.rpow_neg_one] at ht
    simpa only [div_eq_mul_inv] using ht
  have hu := hcard.trans (hm N hN A hA hh)
  rw [Real.rpow_sub hn,Real.rpow_natCast,← mul_div_assoc] at hu
  have he : α*(N:ℝ)^c ≤ C := by
    apply le_of_mul_le_mul_right _ (pow_pos hn d)
    simpa only [mul_assoc,mul_comm ((N:ℝ)^c) ((N:ℝ)^d)] using (le_div_iff₀ (by positivity)).mp hu
  linarith [(div_le_iff₀ hα).mp hlow]

end
end LottTheorems.Simplex
