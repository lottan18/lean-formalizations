import LottTheorems.Simplex.KimOrbit

/-! Unfolding the flag sum in Kim §5 on the integer quotient.
For each flag G choose u carrying the reference flag F to G.
The disjoint union of u⁻¹D is a Borel transversal for Stab(F).
All heights use the same transversal. -/
open MeasureTheory Set SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
noncomputable section
namespace LottTheorems.Simplex
variable {n r b : ℕ}

def KimDomain (D : Set (RealSL n)) : Prop :=
  ∀ x : RealSL n, ∃! u : IntegerSL n, integerCast n u * x ∈ D

def KimOrbitDomain (F : KimFlags n r b) (E : Set (RealSL n)) : Prop :=
  ∀ x : RealSL n, ∃! u : kimStabilizer F, integerCast n u.val * x ∈ E

theorem exists_kimDomain (n : ℕ) :
    ∃ D : Set (RealSL n), MeasurableSet D ∧ KimDomain D ∧ 0 < haarMeasure n D := by
  obtain ⟨D,hm,hd⟩ := borel_transversal (integerSubgroup n)
  have hh : IsFundamentalDomain (integerSubgroup n) D (haarMeasure n) :=
    IsFundamentalDomain.mk' hm.nullMeasurableSet hd
  have hν : haarMeasure n ≠ 0 := by
    intro hz
    have hp := isOpen_univ.measure_pos (haarMeasure n) univ_nonempty
    simp [hz] at hp
  refine ⟨D,hm,?_,pos_iff_ne_zero.mpr (hh.measure_ne_zero hν)⟩
  intro x
  obtain ⟨⟨_,u,rfl⟩,hu,hu'⟩ := hd x
  refine ⟨u,hu,fun v hv => integerCast_injective n ?_⟩
  exact congrArg Subtype.val (hu' ⟨_,v,rfl⟩ hv)

theorem KimDomain.unique {D : Set (RealSL n)} (hD : KimDomain D)
    (x : RealSL n) {u v : IntegerSL n} (hu : integerCast n u * x ∈ D)
    (hv : integerCast n v * x ∈ D) : u = v := (hD x).unique hu hv

theorem kim_unfold {D : Set (RealSL n)} (hm : MeasurableSet D) (hd : KimDomain D)
    (hr : 0 < r) (F : KimFlags n r b) :
    ∃ E : Set (RealSL n), MeasurableSet E ∧ KimOrbitDomain F E ∧
      ∀ H₁ H₂ : ℝ, (∫⁻ x in D,
        transportedFlagCount (inverseFrame x).toContinuousLinearMap r b H₁ H₂
          ∂haarMeasure n) = haarMeasure n (kimWindow F H₁ H₂ ∩ E) := by
  choose t ht using kimMove_transitive hr F
  let V (G : KimFlags n r b) := (fun x => integerCast n (t G) * x) ⁻¹' D
  have hv (G) : MeasurableSet (V G) :=
    hm.preimage (measurable_const.mul measurable_id)
  have hdj : Pairwise (Function.onFun Disjoint V) := by
    intro G K h
    apply disjoint_left.mpr
    intro x hx hy
    have e : t G = t K := hd.unique x hx hy
    exact h ((ht G).symm.trans ((congrArg (fun u => kimMove u F) e).trans (ht K)))
  refine ⟨⋃ G, V G,MeasurableSet.iUnion hv,?_,?_⟩
  · intro x
    obtain ⟨a,ha,ua⟩ := hd x
    let G := kimMove a F
    have hs : (t G)⁻¹*a ∈ kimStabilizer F := by
      change kimMove ((t G)⁻¹*a) F = F
      rw [kimMove_mul]
      refine (congrArg (kimMove (t G)⁻¹) (ht G).symm).trans ?_
      rw [← kimMove_mul, inv_mul_cancel, kimMove_one]
    refine ⟨⟨_,hs⟩,mem_iUnion.mpr ⟨G,?_⟩,?_⟩
    · change integerCast n (t G) * (integerCast n ((t G)⁻¹*a) * x) ∈ D
      rw [← mul_assoc, ← map_mul, mul_inv_cancel_left]
      exact ha
    · intro v h
      obtain ⟨K,hK⟩ := mem_iUnion.mp h
      change integerCast n (t K) * (integerCast n v.val * x) ∈ D at hK
      rw [← mul_assoc, ← map_mul] at hK
      have eq := ua _ hK
      have he : G = K := by
        change kimMove a F = K
        rw [← eq, kimMove_mul, show kimMove v.val F = F from v.property, ht]
      apply Subtype.ext
      change v.val = (t G)⁻¹*a
      rw [he, ← eq, inv_mul_cancel_left]
  · intro H₁ H₂
    rw [kim_lintegral_tsum, inter_iUnion, measure_iUnion
      (fun i j h => (hdj h).mono inter_subset_right inter_subset_right)
      (fun i => (measurable_kimWindow F H₁ H₂).inter (hv i))]
    apply tsum_congr
    intro G
    rw [← measure_preimage_mul (haarMeasure n) (integerCast n (t G))
      (kimWindow G H₁ H₂ ∩ D), preimage_inter]
    have he : (fun x => integerCast n (t G) * x) ⁻¹' kimWindow G H₁ H₂ =
        kimWindow F H₁ H₂ := by
      have hw := kimWindow_move F H₁ H₂ (t G)
      rw [ht] at hw
      rw [hw]
      ext x
      simp only [mem_preimage, inv_mul_cancel_left]
    rw [he]
end LottTheorems.Simplex
end
