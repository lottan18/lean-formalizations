import LottTheorems.Simplex.KimCounting

/-! Packing integer vectors modulo a lattice along a column of a complete flag. -/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeGeometry MeasureTheory Module Metric
open scoped Classical Pointwise ENNReal
noncomputable section
set_option maxHeartbeats 650000

def directBall (j : ℕ) := volume.real (closedBall (0 : Ambient j) 1)
theorem directBall_pos (j : ℕ) : 0 < directBall j :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ (by norm_num : (0:ℝ)<1)).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne

private theorem directBall_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r^finrank ℝ E * directBall (finrank ℝ E) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  have h := e.measurePreserving.measure_preimage
    (s:=closedBall 0 1) measurableSet_closedBall.nullMeasurableSet
  have he : e ⁻¹' closedBall 0 1 = closedBall 0 1 := by ext; simp
  rw [he] at h
  rw [measureReal_def,Measure.addHaar_closedBall' volume x hr,h,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]
  rfl

def directCost (n j : ℕ) : ℝ :=
  2^(n-j) * directBall (n-j) /
    (((1:ℝ)/8)^j * directBall j * (((1:ℝ)/8)^(n-j) * directBall (n-j)))

theorem directCost_pos (n j : ℕ) : 0 < directCost n j := by
  have := directBall_pos j
  have := directBall_pos (n-j)
  unfold directCost
  positivity

theorem integer_norm_lt_one {n : ℕ} (x : Fin n → ℤ) (h : ‖integerEmbedding n x‖ < 1) :
    x = 0 := by
  funext i
  have hi : ‖(x i:ℝ)‖ < 1 := (PiLp.norm_apply_le (integerEmbedding n x) i).trans_lt h
  rw [Real.norm_eq_abs] at hi
  have ha : |x i| < 1 := by exact_mod_cast hi
  rw [abs_lt] at ha
  change x i = 0
  omega

/-- A tube modulo W is measured in one fundamental domain of K in W.
Any translates intersecting within the tube violate the integer spacing. -/
theorem directTubePacking {E V I : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (K : Submodule ℤ E) [DiscreteTopology K] [IsZLattice ℝ K]
    (x : I → E) (y : I → V) {T : ℝ} (ht : 1 ≤ T) (hy : ∀ i, ‖y i‖ ≤ T)
    (hsep : ∀ i j (p q : K), ‖(p.val+x i)-(q.val+x j)‖ + ‖y i-y j‖ < 1 → i=j ∧ p=q) :
    (Fintype.card I:ℝ) * (((1:ℝ)/8)^finrank ℝ E * directBall (finrank ℝ E) *
      (((1:ℝ)/8)^finrank ℝ V * directBall (finrank ℝ V))) ≤
      ZLattice.covolume K * ((2*T)^finrank ℝ V * directBall (finrank ℝ V)) := by
  let _ : VAddInvariantMeasure K E volume :=
    (inferInstance : VAddInvariantMeasure K.toAddSubgroup E volume)
  let b := Module.Free.chooseBasis ℤ K
  let D := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ K)
  have hd : IsAddFundamentalDomain K D volume := ZLattice.isAddFundamentalDomain b volume
  have hd' : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet _
  have hdf : volume D ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  let X i (p : K) := (p +ᵥ closedBall (x i) (1/8)) ∩ D
  let Y i := closedBall (y i) (1/8)
  let Z i := (⋃ p, X i p) ×ˢ Y i
  have hm (i p) : MeasurableSet (X i p) := by
    exact (measurableSet_closedBall.const_vadd _).inter hd'
  have hZ (i) : MeasurableSet (Z i) := (MeasurableSet.iUnion (hm i)).prod measurableSet_closedBall
  have hh (i j p q a) (hi : a ∈ X i p) (hj : a ∈ X j q) :
      ‖(p.val+x i)-(q.val+x j)‖ ≤ 1/4 := by
    have he (i p) (h : a ∈ X i p) : dist a (p.val+x i) ≤ 1/8 := by
      obtain ⟨⟨a',ha',rfl⟩,_⟩ := h
      change dist (p.val+a') (p.val+x i) ≤ _
      rwa [dist_add_left]
    rw [← dist_eq_norm]
    linarith [he i p hi,he j q hj,dist_triangle_left (p.val+x i) (q.val+x j) a]
  have hdisj : Pairwise (Function.onFun Disjoint Z) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro ⟨a,b'⟩ ⟨hi,hyi⟩ ⟨hj,hyj⟩
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hi
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hj
    apply hij
    refine (hsep i j p q ?_).1
    have hyi' : dist b' (y i) ≤ 1/8 := hyi
    have hyj' : dist b' (y j) ≤ 1/8 := hyj
    rw [← dist_eq_norm (y i)]
    linarith [hh i j p q a hp hq,dist_triangle_left (y i) (y j) b']
  have hX (i) : volume (⋃ p, X i p) = volume (closedBall (x i) (1/8)) := by
    rw [hd.measure_eq_tsum (closedBall (x i) (1/8))]
    apply measure_iUnion _ (hm i)
    intro p q hpq
    apply Set.disjoint_left.mpr
    intro a hi hj
    exact hpq (hsep i i p q (by rw [sub_self,norm_zero]; linarith [hh i i p q a hi hj])).2
  have hsub : (⋃ i, Z i) ⊆ D ×ˢ closedBall 0 (2*T) := by
    intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hi.1
    refine ⟨hp.2,?_⟩
    have hb : dist z.2 (y i) ≤ 1/8 := hi.2
    rw [mem_closedBall]
    refine (dist_triangle _ (y i) _).trans ?_
    rw [dist_zero_right]
    linarith [hy i]
  let μ : Measure (E × V) := volume.prod volume
  have hvol (i) : μ.real (Z i) =
      ((1:ℝ)/8)^finrank ℝ E * directBall (finrank ℝ E) *
        (((1:ℝ)/8)^finrank ℝ V * directBall (finrank ℝ V)) := by
    unfold Z Y μ
    rw [measureReal_prod_prod,measureReal_def,hX,← measureReal_def,
      directBall_eq _ (by norm_num),directBall_eq _ (by norm_num)]
  have hb : μ (D ×ˢ closedBall 0 (2*T)) ≠ ⊤ := by
    unfold μ
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hdf (isCompact_closedBall _ _).measure_lt_top.ne
  have hh' := measureReal_mono (μ:=μ) hsub hb
  rw [measureReal_iUnion_fintype hdisj hZ
    (fun i => ne_top_of_le_ne_top hb (measure_mono ((Set.subset_iUnion Z i).trans hsub)))] at hh'
  simp_rw [hvol] at hh'
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at hh'
  refine hh'.trans_eq ?_
  unfold μ
  rw [measureReal_prod_prod, directBall_eq _ (by linarith),
    ZLattice.covolume_eq_measure_fundamentalDomain K volume hd]

end
end LottTheorems.Simplex
