import SimplexDensity.LatticeKimConstants

/-!
# Kim's arbitrary-length rational-flag mean statement

The full mean formula is an explicit proposition, not a proved theorem.
Its two-step specialization is proved to be exactly the mean interface used
by the integer-matrix counting argument.
-/

noncomputable section
open scoped BigOperators ENNReal Classical
open Module MeasureTheory SimplexDensity.LatticeGeometry

namespace SimplexDensity.LatticeCount

/-- The dimensions `d₀ = 0 < d₁ < ... < dₖ < dₖ₊₁ = n` of a nonempty flag.
Only the indicated finite interval of `rank` is used. -/
structure KimFlagType (n k : ℕ) where
  length_pos : 0 < k
  rank : ℕ → ℕ
  rank_zero : rank 0 = 0
  rank_last : rank (k + 1) = n
  strict : StrictMonoOn rank (Set.Icc 0 (k + 1))

theorem KimFlagType.rank_lt {n k : ℕ} (D : KimFlagType n k) {i j : ℕ}
    (hj : j ≤ k + 1) (hij : i < j) : D.rank i < D.rank j :=
  D.strict ⟨by omega, by omega⟩ ⟨by omega, hj⟩ hij

theorem KimFlagType.rank_lt_n {n k : ℕ} (D : KimFlagType n k) {i : ℕ}
    (hi : i < k + 1) : D.rank i < n := by
  simpa only [D.rank_last] using D.rank_lt le_rfl hi

theorem KimFlagType.rank_le_n {n k : ℕ} (D : KimFlagType n k) {i : ℕ}
    (hi : i ≤ k + 1) : D.rank i ≤ n := by
  rcases hi.eq_or_lt with h | h
  · simp [h, D.rank_last]
  · exact (D.rank_lt_n h).le

/-- A rational flag in the integer lattice consists of primitive (saturated)
submodules, ordered by inclusion. Its transport indexes the rational flags in
the lattice determined by a real invertible frame. -/
structure PrimitiveChain (n k : ℕ) where
  lattice : Fin k → Submodule ℤ (Fin n → ℤ)
  primitive : ∀ i, IsPrimitive (lattice i)
  monotone : Monotone lattice

@[ext] theorem PrimitiveChain.ext {n k : ℕ} {F G : PrimitiveChain n k}
    (h : ∀ i, F.lattice i = G.lattice i) : F = G := by
  cases F
  cases G
  simp only at h
  congr
  exact funext h

def kimFlagCoefficient {n k : ℕ} (D : KimFlagType n k) : ℝ :=
  kimLatticeCoefficient n (D.rank 1) *
    ∏ i ∈ Finset.Icc 1 (k - 1),
      (((n - D.rank (i - 1) : ℕ) : ℝ) /
        ((D.rank (i + 1) - D.rank (i - 1) : ℕ) : ℝ)) *
          kimLatticeCoefficient (n - D.rank i) (D.rank (i + 1) - D.rank i)

/-- The exponent of the `i+1`-st height is `dᵢ₊₂ - dᵢ`. -/
def kimHeightExponent {n k : ℕ} (D : KimFlagType n k) (i : Fin k) : ℕ :=
  D.rank (i.val + 2) - D.rank i.val

theorem kimHeightExponent_pos {n k : ℕ} (D : KimFlagType n k) (i : Fin k) :
    0 < kimHeightExponent D i := by
  apply Nat.sub_pos_of_lt
  exact D.rank_lt (by omega) (by omega)

theorem kimFlagCoefficient_pos {n k : ℕ} (D : KimFlagType n k) :
    0 < kimFlagCoefficient D := by
  have hn : 0 < n := by
    simpa only [D.rank_zero] using D.rank_lt_n (show 0 < k + 1 by omega)
  have hk := D.length_pos
  unfold kimFlagCoefficient
  apply mul_pos (kimLatticeCoefficient_pos hn (D.rank_le_n (by omega)))
  apply Finset.prod_pos
  intro i hi
  obtain ⟨hi, hik⟩ := Finset.mem_Icc.mp hi
  have hprev : D.rank (i - 1) < n := D.rank_lt_n (by omega)
  have hgap : D.rank (i - 1) < D.rank (i + 1) := D.rank_lt (by omega) (by omega)
  have hcurrent : D.rank i < n := D.rank_lt_n (by omega)
  have hnext : D.rank (i + 1) ≤ n := D.rank_le_n (by omega)
  apply mul_pos
  · exact div_pos (by exact_mod_cast (Nat.sub_pos_of_lt hprev))
      (by exact_mod_cast (Nat.sub_pos_of_lt hgap))
  · exact kimLatticeCoefficient_pos (Nat.sub_pos_of_lt hcurrent) (by omega)

def TransportedBoundedChains {n k : ℕ} (g : Ambient n →L[ℝ] Ambient n)
    (D : KimFlagType n k) (H : Fin k → ℝ) :=
  {F : PrimitiveChain n k // ∀ i,
    finrank ℤ (F.lattice i) = D.rank (i.val + 1) ∧ transportedDet g (F.lattice i) ≤ H i}

def transportedChainCount {n k : ℕ} (g : Ambient n →L[ℝ] Ambient n)
    (D : KimFlagType n k) (H : Fin k → ℝ) : ℝ≥0∞ :=
  ENat.card (TransportedBoundedChains g D H)

/-- The exact arbitrary-length numerical mean identity. This predicate does
not assert that the supplied measure is the invariant probability measure on
the space of unimodular lattices; constructing that model and proving the
identity remain the external theorem. -/
def KimFlagMean {X : Type*} [MeasurableSpace X] {n k : ℕ}
    (μ : Measure X) (frame : X → Ambient n ≃L[ℝ] Ambient n) (D : KimFlagType n k) : Prop :=
  ∀ H : Fin k → ℝ, (∀ i, 0 ≤ H i) →
    (∫⁻ x, transportedChainCount (frame x).toContinuousLinearMap D H ∂μ) =
      ENNReal.ofReal (kimFlagCoefficient D * ∏ i, H i ^ kimHeightExponent D i)

/-- Kim's full flag mean statement in a supplied measured model. No instance
of this proposition is postulated or proved in this file. -/
def KimFullFlagMean {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) (frame : X → Ambient n ≃L[ℝ] Ambient n) : Prop :=
  ∀ k : ℕ, ∀ D : KimFlagType n k, KimFlagMean μ frame D

def twoStepRanks (n d₁ d₂ : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then d₁ else if i = 2 then d₂ else n

def twoStepFlagType {n d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂ : d₂ < n) : KimFlagType n 2 where
  length_pos := by decide
  rank := twoStepRanks n d₁ d₂
  rank_zero := by simp [twoStepRanks]
  rank_last := by simp [twoStepRanks]
  strict := by
    intro i hi j hj hij
    have hi' : i ≤ 3 := hi.2
    have hj' : j ≤ 3 := hj.2
    interval_cases i <;> interval_cases j <;> simp_all [twoStepRanks] <;> omega

theorem kimFlagCoefficient_twoStep {n d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂ : d₂ < n) :
    kimFlagCoefficient (twoStepFlagType hd₁ hd₁₂ hd₂) = kimTwoFlagCoefficient n d₁ d₂ := by
  simp [kimFlagCoefficient, twoStepFlagType, twoStepRanks, kimTwoFlagCoefficient,
    mul_assoc]

def primitiveFlagChainEquiv (n : ℕ) : PrimitiveFlag n ≃ PrimitiveChain n 2 where
  toFun F := {
    lattice := ![F.lower, F.upper]
    primitive := by intro i; fin_cases i <;> simp [F.lower_primitive, F.upper_primitive]
    monotone := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [F.inclusion] }
  invFun F := {
    lower := F.lattice 0
    upper := F.lattice 1
    inclusion := F.monotone (by decide)
    lower_primitive := F.primitive 0
    upper_primitive := F.primitive 1 }
  left_inv F := by apply PrimitiveFlag.ext <;> rfl
  right_inv F := by apply PrimitiveChain.ext; intro i; fin_cases i <;> rfl

def twoStepBoundedEquiv {n d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂ : d₂ < n)
    (g : Ambient n →L[ℝ] Ambient n) (H₁ H₂ : ℝ) :
    TransportedBoundedFlags g d₁ d₂ H₁ H₂ ≃
      TransportedBoundedChains g (twoStepFlagType hd₁ hd₁₂ hd₂) ![H₁, H₂] := by
  apply Equiv.subtypeEquiv (primitiveFlagChainEquiv n)
  intro F
  simp [primitiveFlagChainEquiv, twoStepFlagType, twoStepRanks, Fin.forall_fin_two]
  tauto

theorem transportedChainCount_twoStep {n d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂ : d₂ < n)
    (g : Ambient n →L[ℝ] Ambient n) (H₁ H₂ : ℝ) :
    transportedChainCount g (twoStepFlagType hd₁ hd₁₂ hd₂) ![H₁, H₂] =
      transportedFlagCount g d₁ d₂ H₁ H₂ := by
  unfold transportedChainCount transportedFlagCount
  rw [ENat.card_congr (twoStepBoundedEquiv hd₁ hd₁₂ hd₂ g H₁ H₂)]

theorem KimFlagMean.twoStep {X : Type*} [MeasurableSpace X] {n d₁ d₂ : ℕ}
    {μ : Measure X} {frame : X → Ambient n ≃L[ℝ] Ambient n}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂ : d₂ < n)
    (h : KimFlagMean μ frame (twoStepFlagType hd₁ hd₁₂ hd₂)) :
    KimTwoStepFlagMean μ frame d₁ d₂ := by
  intro H₁ H₂ hH₁ hH₂
  have hh := h ![H₁, H₂] (by intro i; fin_cases i <;> simpa)
  simp only [transportedChainCount_twoStep, kimFlagCoefficient_twoStep] at hh
  convert hh using 1
  simp [kimHeightExponent, twoStepFlagType, twoStepRanks, Fin.prod_univ_two,
    mul_assoc]

theorem KimFullFlagMean.twoStep {X : Type*} [MeasurableSpace X] {n d₁ d₂ : ℕ}
    {μ : Measure X} {frame : X → Ambient n ≃L[ℝ] Ambient n}
    (h : KimFullFlagMean μ frame) (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂ : d₂ < n) :
    KimTwoStepFlagMean μ frame d₁ d₂ :=
  (h 2 (twoStepFlagType hd₁ hd₁₂ hd₂)).twoStep hd₁ hd₁₂ hd₂

theorem kimFlagMean_twoStep_iff {X : Type*} [MeasurableSpace X] {n d₁ d₂ : ℕ}
    {μ : Measure X} {frame : X → Ambient n ≃L[ℝ] Ambient n}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hd₂ : d₂ < n) :
    KimFlagMean μ frame (twoStepFlagType hd₁ hd₁₂ hd₂) ↔
      KimTwoStepFlagMean μ frame d₁ d₂ := by
  refine ⟨fun h => h.twoStep hd₁ hd₁₂ hd₂, ?_⟩
  intro h H hH
  have heq : H = ![H 0, H 1] := by funext i; fin_cases i <;> rfl
  rw [heq]
  simp only [transportedChainCount_twoStep, kimFlagCoefficient_twoStep]
  have hh := h (H 0) (H 1) (hH 0) (hH 1)
  convert hh using 1
  simp [kimHeightExponent, twoStepFlagType, twoStepRanks, Fin.prod_univ_two, mul_assoc]

/-- A sufficient measured model for the full theorem, with normalization and
determinant-one frames made explicit. Existence and the mean formula are not
asserted; this record can be obtained either from a measurable quotient section
or from normalized Haar measure restricted to a fundamental domain. -/
structure KimFullMeanModel (n : ℕ) where
  Space : Type
  measurableSpace : MeasurableSpace Space
  measure : @Measure Space measurableSpace
  probability : @IsProbabilityMeasure Space measurableSpace measure
  frame : Space → Ambient n ≃L[ℝ] Ambient n
  frame_det_one : ∀ x, (frame x).toLinearMap.det = 1
  frame_norm_measurable : @Measurable Space ℝ measurableSpace inferInstance
    (fun x => ‖(frame x).toContinuousLinearMap‖)
  mean : @KimFullFlagMean Space measurableSpace n measure frame

def KimFullMeanModel.toTwoStep {n : ℕ} (M : KimFullMeanModel n) : KimMeanModel n := by
  let : MeasurableSpace M.Space := M.measurableSpace
  exact {
    Space := M.Space
    measurableSpace := M.measurableSpace
    measure := M.measure
    probability := M.probability
    frame := M.frame
    frame_det_one := M.frame_det_one
    frame_norm_measurable := M.frame_norm_measurable
    mean := fun _ _ hd₁ hd₁₂ hd₂ => M.mean.twoStep hd₁ hd₁₂ hd₂ }

theorem KimFullMeanModel.matrixLatticeEstimates {n s t : ℕ} (M : KimFullMeanModel n)
    (hn : s + t < n) : Nonempty (MatrixLatticeEstimates n s t) :=
  M.toTwoStep.matrixLatticeEstimates hn

end SimplexDensity.LatticeCount
