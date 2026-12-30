import LottTheorems.Simplex.KimNormalizationFrameVectors

/-! # Lattice-point asymptotics on a fixed frame

The count divided by R^n tends to the volume of the unit ball by
the lattice Riemann sum theorem. We index R by m+1 in the normalized
counts to keep every denominator strictly positive. -/

noncomputable section
open MeasureTheory Module Set Filter SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped Pointwise ENNReal Topology
namespace LottTheorems.Simplex.Kim
variable {n : ℕ}

theorem scaled_grid_card (x : RealSL n) {R : ℝ} (hR : 0 < R) :
    Nat.card (shortVectors x R) =
      Nat.card ↥(Metric.closedBall (0:Ambient n) 1 ∩ R⁻¹ • (frameGrid x : Set (Ambient n))) := by
  have h (z : Fin n → ℤ) : R⁻¹ • vectorAt x z ∈ Metric.closedBall (0:Ambient n) 1 ↔
      z ∈ shortVectors x R := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),
      inv_mul_eq_div,div_le_iff₀ hR,one_mul]
    rfl
  let g : shortVectors x R → ↥(Metric.closedBall (0:Ambient n) 1 ∩
      R⁻¹ • (frameGrid x : Set (Ambient n))) := fun z =>
    ⟨R⁻¹ • vectorAt x z.val,(h z.val).mpr z.property,
      vectorAt x z.val,(mem_frameGrid x _).mpr ⟨z.val,rfl⟩,rfl⟩
  refine Nat.card_congr (Equiv.ofBijective g ⟨?_,?_⟩)
  · intro z w hz
    have he : R⁻¹ • vectorAt x z.val = R⁻¹ • vectorAt x w.val := congrArg Subtype.val hz
    exact Subtype.ext ((vectorAt_injective x) (smul_right_injective _ (inv_ne_zero hR.ne') he))
  · rintro ⟨v,hv,u,hu,rfl⟩
    obtain ⟨z,rfl⟩ := (mem_frameGrid x u).mp hu
    exact ⟨⟨z,(h z).mp hv⟩,rfl⟩

theorem shortVectors_limit (hn : 0 < n) (x : RealSL n) :
    Tendsto (fun R : ℕ => (Nat.card (shortVectors x R) : ℝ) / (R:ℝ)^n)
      atTop (𝓝 (kimUnitBallVolume n)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hzero : volume (frontier (Metric.closedBall (0:Ambient n) 1)) = 0 :=
    measure_mono_null Metric.frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume _ _)
  have h := ZLattice.covolume.tendsto_card_div_pow' (frameGrid x)
    Metric.isBounded_closedBall measurableSet_closedBall hzero
  rw [frameGrid_covolume,div_one,volume_real_closedBall zero_le_one,one_pow,one_mul,
    show finrank ℝ (Ambient n) = n from finrank_euclideanSpace_fin,
    ← kimUnitBallVolume_eq] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with R hR
  rw [scaled_grid_card x (by positivity : 0 < (R:ℝ))]

def normalizedCount (m : ℕ) (x : RealSL n) : ℝ≥0∞ :=
  vectorCount ((m:ℝ)+1) x * ENNReal.ofReal (1 / ((m:ℝ)+1)^n)

theorem normalizedCount_limit (hn : 0 < n) (x : RealSL n) :
    Tendsto (fun m : ℕ => normalizedCount m x) atTop (𝓝 (ENNReal.ofReal (kimUnitBallVolume n))) := by
  have h := (shortVectors_limit hn x).comp (tendsto_add_atTop_nat 1)
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards with m
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,normalizedCount,vectorCount]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),mul_one_div]

theorem measurable_normalizedCount (m : ℕ) : Measurable (normalizedCount m : RealSL n → ℝ≥0∞) :=
  (measurable_vectorCount _).mul measurable_const

end LottTheorems.Simplex.Kim
