import SimplexDensity.LatticeCount
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Measure.Count

/-!
# Transport of primitive flags and the mean-to-fixed-lattice reduction

The determinant of a transported integer lattice is its original covolume
times the volume Jacobian of the transporting linear map on its real span.
Primitive flags in a transported lattice are indexed by their pullbacks to
the integer lattice. Extended cardinalities retain the value infinity, so
finiteness of a bounded flag set is a conclusion of the mean bound.
-/

noncomputable section
open scoped BigOperators ENNReal
open Module MeasureTheory
open SimplexDensity.LatticeGeometry

namespace SimplexDensity.LatticeCount

theorem normDet_le_of_norm_bound {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (f : E →ₗ[ℝ] V) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ B * ‖x‖) :
    f.normDet ≤ (Nat.factorial (finrank ℝ E) : ℝ) * B ^ finrank ℝ E := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have hb : ∀ i, ‖f (b i)‖ ≤ B := by
    intro i
    simpa only [b.norm_eq_one, mul_one] using hf (b i)
  have hgram : ∀ i j, |Matrix.gram ℝ (fun i => f (b i)) i j| ≤ B ^ 2 := by
    intro i j
    apply (abs_real_inner_le_norm _ _).trans
    simpa only [pow_two] using mul_le_mul (hb i) (hb j) (norm_nonneg _) hB
  have habs := abs_det_le_factorial_mul_pow _ (sq_nonneg B) hgram
  rw [← f.normDet_sq_eq_det_gram b, abs_of_nonneg (sq_nonneg _), Fintype.card_fin] at habs
  have hfac : (1 : ℝ) ≤ Nat.factorial (finrank ℝ E) := by
    exact_mod_cast Nat.factorial_pos (finrank ℝ E)
  have hfac₂ : (Nat.factorial (finrank ℝ E) : ℝ) ≤
      (Nat.factorial (finrank ℝ E) : ℝ) ^ 2 := by nlinarith
  have hfinal := mul_le_mul_of_nonneg_right hfac₂ (pow_nonneg hB (2 * finrank ℝ E))
  apply (sq_le_sq₀ f.normDet_nonneg (by positivity)).mp
  apply habs.trans
  convert hfinal using 1 <;> simp only [mul_pow, ← pow_mul]; ring

def transportedDet {n : ℕ} (g : Ambient n →L[ℝ] Ambient n)
    (L : Submodule ℤ (Fin n → ℤ)) : ℝ :=
  (g.toLinearMap.domRestrict (realSpan L)).normDet * latticeDet L

theorem transportedDet_nonneg {n : ℕ} (g : Ambient n →L[ℝ] Ambient n)
    (L : Submodule ℤ (Fin n → ℤ)) : 0 ≤ transportedDet g L :=
  mul_nonneg (LinearMap.normDet_nonneg _) (latticeDet_nonneg _)

theorem transportedDet_id {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) :
    transportedDet (ContinuousLinearMap.id ℝ (Ambient n)) L = latticeDet L := by
  simp [transportedDet, LinearMap.domRestrict]

/-- The transported determinant really is the Euclidean volume of a
transported fundamental domain, in its own dimension. -/
theorem transportedDet_eq_fundamentalDomain_volume {n : ℕ} {ι : Type*} [Finite ι]
    (g : Ambient n →L[ℝ] Ambient n) (L : Submodule ℤ (Fin n → ℤ))
    (b : Basis ι ℤ (latticeInSpan L)) :
    Measure.euclideanHausdorffMeasure (finrank ℤ L)
      ((g.toLinearMap.domRestrict (realSpan L)) ''
        ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ (latticeInSpan L))) =
      ENNReal.ofReal (transportedDet g L) := by
  rw [← realSpan_rank_eq, LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume]
  have hD := ZLattice.isAddFundamentalDomain b volume
  have hfinite : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ (latticeInSpan L))) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hvol : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ (latticeInSpan L))) =
      ENNReal.ofReal (latticeDet L) := by
    rw [latticeDet, ZLattice.covolume_eq_measure_fundamentalDomain _ volume hD,
      measureReal_def, ENNReal.ofReal_toReal hfinite]
  rw [hvol, transportedDet, ENNReal.ofReal_mul (LinearMap.normDet_nonneg _)]

theorem transportedDet_le {n : ℕ} (g : Ambient n →L[ℝ] Ambient n)
    (L : Submodule ℤ (Fin n → ℤ)) {B : ℝ} (hB : 0 ≤ B) (hg : ‖g‖ ≤ B) :
    transportedDet g L ≤
      ((Nat.factorial (finrank ℤ L) : ℝ) * B ^ finrank ℤ L) * latticeDet L := by
  apply mul_le_mul_of_nonneg_right _ (latticeDet_nonneg _)
  rw [← realSpan_rank_eq]
  apply normDet_le_of_norm_bound _ hB
  intro x
  exact (g.le_opNorm x.val).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg x))

def TransportedBoundedFlags {n : ℕ} (g : Ambient n →L[ℝ] Ambient n)
    (d₁ d₂ : ℕ) (H₁ H₂ : ℝ) :=
  {F : PrimitiveFlag n // finrank ℤ F.lower = d₁ ∧ finrank ℤ F.upper = d₂ ∧
    transportedDet g F.lower ≤ H₁ ∧ transportedDet g F.upper ≤ H₂}

def transportedFlagCount {n : ℕ} (g : Ambient n →L[ℝ] Ambient n)
    (d₁ d₂ : ℕ) (H₁ H₂ : ℝ) : ℝ≥0∞ :=
  ENat.card (TransportedBoundedFlags g d₁ d₂ H₁ H₂)

/-- The identity-on-pullbacks injection is the bijective transport of
rational flags, restricted to the two determinant bounds. -/
def transportBoundedFlag {n d₁ d₂ : ℕ} (g : Ambient n →L[ℝ] Ambient n)
    {B H₁ H₂ : ℝ} (hB : 0 ≤ B) (hg : ‖g‖ ≤ B) :
    BoundedPrimitiveFlags n d₁ d₂ H₁ H₂ →
      TransportedBoundedFlags g d₁ d₂
        (((Nat.factorial d₁ : ℝ) * B ^ d₁) * H₁)
        (((Nat.factorial d₂ : ℝ) * B ^ d₂) * H₂) := fun F =>
  ⟨F.val, F.property.1, F.property.2.1, by
    have h := transportedDet_le g F.val.lower hB hg
    rw [F.property.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left F.property.2.2.1 (by positivity)), by
    have h := transportedDet_le g F.val.upper hB hg
    rw [F.property.2.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left F.property.2.2.2 (by positivity))⟩

theorem transportBoundedFlag_injective {n d₁ d₂ : ℕ} (g : Ambient n →L[ℝ] Ambient n)
    {B H₁ H₂ : ℝ} (hB : 0 ≤ B) (hg : ‖g‖ ≤ B) :
    Function.Injective (transportBoundedFlag (d₁ := d₁) (d₂ := d₂)
      (H₁ := H₁) (H₂ := H₂) g hB hg) := by
  intro F G h
  apply Subtype.ext
  exact congrArg (fun a : TransportedBoundedFlags g d₁ d₂ _ _ => a.val) h

theorem transported_flag_count_dominates {n d₁ d₂ : ℕ} (g : Ambient n →L[ℝ] Ambient n)
    {B H₁ H₂ : ℝ} (hB : 0 ≤ B) (hg : ‖g‖ ≤ B) :
    (ENat.card (BoundedPrimitiveFlags n d₁ d₂ H₁ H₂) : ℝ≥0∞) ≤
      transportedFlagCount g d₁ d₂ (((Nat.factorial d₁ : ℝ) * B ^ d₁) * H₁)
        (((Nat.factorial d₂ : ℝ) * B ^ d₂) * H₂) := by
  unfold transportedFlagCount
  exact_mod_cast ENat.card_le_card_of_injective
    (transportBoundedFlag_injective (d₁ := d₁) (d₂ := d₂) (H₁ := H₁) (H₂ := H₂) g hB hg)

/-- A finite mean bounds an extended cardinal and, in particular, proves
finiteness. This avoids assuming bounded flag sets finite before the transfer. -/
theorem finite_card_bound_of_local_mean {X A : Type*} [MeasurableSpace X]
    (μ : Measure X) {U : Set X} (hU : MeasurableSet U) (hUpos : 0 < μ.real U)
    (F : X → ℝ≥0∞) {M : ℝ} (hM : 0 ≤ M)
    (hlocal : ∀ x ∈ U, (ENat.card A : ℝ≥0∞) ≤ F x)
    (hmean : ∫⁻ x, F x ∂μ = ENNReal.ofReal M) :
    Finite A ∧ (Nat.card A : ℝ) ≤ M / μ.real U := by
  have hUzero : μ U ≠ 0 := by
    intro h
    simp [measureReal_def, h] at hUpos
  have hbound : (ENat.card A : ℝ≥0∞) * μ U ≤ ENNReal.ofReal M := by
    calc
      (ENat.card A : ℝ≥0∞) * μ U = ∫⁻ _x in U, (ENat.card A : ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ x in U, F x ∂μ := by
        apply lintegral_mono_ae
        exact (ae_restrict_mem hU).mono hlocal
      _ ≤ ∫⁻ x, F x ∂μ := by
        simpa using lintegral_mono_set (f := F) (μ := μ) (Set.subset_univ U)
      _ = ENNReal.ofReal M := hmean
  have hfinite : Finite A := by
    by_contra h
    let : Infinite A := not_finite_iff_infinite.mp h
    simp [ENat.card_eq_top_of_infinite, ENNReal.top_mul hUzero] at hbound
  let : Finite A := hfinite
  let : Fintype A := Fintype.ofFinite A
  refine ⟨hfinite, (le_div_iff₀ hUpos).mpr ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  simpa [ENat.card_eq_coe_fintype_card, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM,
    measureReal_def, Nat.card_eq_fintype_card] using hreal

/-- Kim's two-step mean identity, with rational flags indexed by their
integer pullbacks along a measurable lattice-space model's chosen frames.
This is an explicit external input, not a theorem proved here. -/
def TwoStepFlagMean {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) (frame : X → Ambient n ≃L[ℝ] Ambient n)
    (d₁ d₂ : ℕ) (a : ℝ) : Prop :=
  ∀ H₁ H₂ : ℝ, 0 ≤ H₁ → 0 ≤ H₂ →
    ∫⁻ x, transportedFlagCount (frame x).toContinuousLinearMap d₁ d₂ H₁ H₂ ∂μ =
      ENNReal.ofReal (a * H₁ ^ d₂ * H₂ ^ (n - d₁))

/-- Concrete determinant distortion supplies the local count domination
needed to pass from Kim's mean formula to the fixed integer lattice. -/
theorem twoHeightFlagCountBound_of_mean {X : Type*} [MeasurableSpace X] {n d₁ d₂ : ℕ}
    (μ : Measure X) (frame : X → Ambient n ≃L[ℝ] Ambient n)
    {U : Set X} (hU : MeasurableSet U) (hUpos : 0 < μ.real U)
    {B a : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hframe : ∀ x ∈ U, ‖(frame x).toContinuousLinearMap‖ ≤ B)
    (hmean : TwoStepFlagMean μ frame d₁ d₂ a) :
    TwoHeightFlagCountBound n d₁ d₂
      (a * ((Nat.factorial d₁ : ℝ) * B ^ d₁) ^ d₂ *
        ((Nat.factorial d₂ : ℝ) * B ^ d₂) ^ (n - d₁) / μ.real U) := by
  intro H₁ H₂ hH₁ hH₂
  have h₁ : 0 ≤ ((Nat.factorial d₁ : ℝ) * B ^ d₁) * H₁ := by positivity
  have h₂ : 0 ≤ ((Nat.factorial d₂ : ℝ) * B ^ d₂) * H₂ := by positivity
  obtain ⟨hf, hc⟩ := finite_card_bound_of_local_mean μ hU hUpos
    (fun x => transportedFlagCount (frame x).toContinuousLinearMap d₁ d₂
      (((Nat.factorial d₁ : ℝ) * B ^ d₁) * H₁)
      (((Nat.factorial d₂ : ℝ) * B ^ d₂) * H₂))
    (by positivity : 0 ≤ a * (((Nat.factorial d₁ : ℝ) * B ^ d₁) * H₁) ^ d₂ *
      (((Nat.factorial d₂ : ℝ) * B ^ d₂) * H₂) ^ (n - d₁))
    (fun x hx => transported_flag_count_dominates _ hB (hframe x hx))
    (hmean _ _ h₁ h₂)
  refine ⟨hf, hc.trans_eq ?_⟩
  simp only [mul_pow]
  ring

/-- Some bounded set of frames has positive mass under every nonzero
finite measure. No local injectivity of a quotient chart is needed. -/
theorem exists_bounded_frame_region {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (frame : X → Ambient n ≃L[ℝ] Ambient n)
    (hmeas : Measurable (fun x => ‖(frame x).toContinuousLinearMap‖)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ U : Set X, MeasurableSet U ∧ 0 < μ.real U ∧
      ∀ x ∈ U, ‖(frame x).toContinuousLinearMap‖ ≤ B := by
  let V : ℕ → Set X := fun k => {x | ‖(frame x).toContinuousLinearMap‖ ≤ (k : ℝ)}
  have hcover : ⋃ k, V k = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨k, hk⟩ := exists_nat_ge ‖(frame x).toContinuousLinearMap‖
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨k, hk⟩ := exists_pos_measure_of_cover hcover hμ
  refine ⟨k, by positivity, V k, measurableSet_le hmeas measurable_const, ?_, fun _ h => h⟩
  exact ENNReal.toReal_pos_iff.mpr ⟨hk, measure_lt_top _ _⟩

theorem TwoHeightFlagCountBound.mono {n d₁ d₂ : ℕ} {C D : ℝ}
    (h : TwoHeightFlagCountBound n d₁ d₂ C) (hCD : C ≤ D) :
    TwoHeightFlagCountBound n d₁ d₂ D := by
  intro H₁ H₂ hH₁ hH₂
  obtain ⟨hf, hc⟩ := h H₁ H₂ hH₁ hH₂
  refine ⟨hf, hc.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD (by positivity)) (by positivity)

/-- All of the fixed-lattice transfer follows from the concrete mean
identity in any finite nonzero measurable model of the lattice space. -/
theorem exists_twoHeightFlagCountBound_of_mean {X : Type*} [MeasurableSpace X] {n d₁ d₂ : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (frame : X → Ambient n ≃L[ℝ] Ambient n)
    (hmeas : Measurable (fun x => ‖(frame x).toContinuousLinearMap‖))
    {a : ℝ} (ha : 0 ≤ a) (hmean : TwoStepFlagMean μ frame d₁ d₂ a) :
    ∃ C : ℝ, 0 < C ∧ TwoHeightFlagCountBound n d₁ d₂ C := by
  obtain ⟨B, hB, U, hU, hUpos, hframe⟩ := exists_bounded_frame_region μ hμ frame hmeas
  let C := a * ((Nat.factorial d₁ : ℝ) * B ^ d₁) ^ d₂ *
    ((Nat.factorial d₂ : ℝ) * B ^ d₂) ^ (n - d₁) / μ.real U
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C + 1, by positivity, ?_⟩
  exact (twoHeightFlagCountBound_of_mean μ frame hU hUpos hB ha hframe hmean).mono (by
    change C ≤ C + 1
    linarith)

/-- The mean identity supplies the uniform flag constant needed for every
rank stratum of an actual bounded orthogonal matrix pair. -/
theorem matrixLatticeEstimates_of_mean {X : Type*} [MeasurableSpace X] {n s t : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (frame : X → Ambient n ≃L[ℝ] Ambient n)
    (hmeas : Measurable (fun x => ‖(frame x).toContinuousLinearMap‖))
    (a : ℕ → ℕ → ℝ) (ha : ∀ r d, 0 ≤ a r d)
    (hmean : ∀ r u, 0 < r → r ≤ s → 0 < u → u ≤ t →
      TwoStepFlagMean μ frame r (n - u) (a r (n - u))) :
    Nonempty (MatrixLatticeEstimates n s t) := by
  classical
  obtain ⟨B, hB, U, hU, hUpos, hframe⟩ := exists_bounded_frame_region μ hμ frame hmeas
  let C : Fin (s + 1) × Fin (t + 1) → ℝ := fun z =>
    a z.1.val (n - z.2.val) * ((Nat.factorial z.1.val : ℝ) * B ^ z.1.val) ^ (n - z.2.val) *
      ((Nat.factorial (n - z.2.val) : ℝ) * B ^ (n - z.2.val)) ^ (n - z.1.val) / μ.real U
  have hC : ∀ z, 0 ≤ C z := by
    intro z
    have := ha z.1.val (n - z.2.val)
    dsimp [C]
    positivity
  refine ⟨{
    flagConstant := ∑ z, C z
    flagConstant_nonneg := Finset.sum_nonneg (fun z _ => hC z)
    flagCount := ?_
  }⟩
  · intro r u hr hrs hu hut
    have h := twoHeightFlagCountBound_of_mean μ frame hU hUpos hB (ha r (n - u)) hframe
      (hmean r u hr hrs hu hut)
    apply h.mono
    exact Finset.single_le_sum (f := C) (fun z _ => hC z)
      (Finset.mem_univ ((⟨r, Nat.lt_succ_of_le hrs⟩, ⟨u, Nat.lt_succ_of_le hut⟩) :
        Fin (s + 1) × Fin (t + 1)))

end SimplexDensity.LatticeCount
