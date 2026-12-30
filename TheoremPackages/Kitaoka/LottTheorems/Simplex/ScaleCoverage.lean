import LottTheorems.Simplex.ScaleArcs
import LottTheorems.Simplex.ScaleRational
import LottTheorems.Simplex.ScaleTorsion
import LottTheorems.Simplex.ScaleChart
import LottTheorems.Simplex.ArithmeticCRT

/-! # The simultaneous major arcs are covered by primitive rational boxes -/

namespace LottTheorems.Simplex
noncomputable section
open Finset MeasureTheory

def rationalCenter {E : Type*} {q : ℕ} (a : E → ZMod q) : UnitAddTorus E :=
  fun i ↦ (((a i).val : ℝ) / (q : ℝ) : ℝ)

def rationalRadius (q : ℕ) (Q R : ℝ) : ℝ := Q / (q*R^2)

/-- The primitive numerator vectors used by the arithmetic moment in Section 8. -/
def primitiveNumerators (E : Type*) [Fintype E] (n : ℕ) : Finset (E → ZMod (n+1)) := by
  classical
  exact univ.filter primitiveNumerator

/-- Every simultaneous major-arc point belongs to a box with a primitive numerator;
common-denominator reduction leaves the center fixed and only enlarges the radius. -/
theorem mem_torusMajorArcs_primitive_cover {K : ℕ} {Q R : ℝ} (hQ : 0 ≤ Q)
    (β : UnitAddTorus (SimplexEdge K)) (hβ : β ∈ torusMajorArcs Q R) :
    ∃ n ∈ range ⌊Q⌋₊, ∃ a ∈ primitiveNumerators (SimplexEdge K) n,
      β ∈ torusChart (rationalCenter a) (rationalRadius (n+1) Q R) := by
  classical
  simp only [torusMajorArcs, Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq] at hβ
  obtain ⟨q, ⟨hq,hqQ⟩, h⟩ := hβ
  choose b hb θ hθ hβθ using fun i ↦ exists_rational_center q hq (β i) (Q/R^2) (h i)
  obtain ⟨q',hq',hle,b',hp,he⟩ := exists_reduced_common_fraction q hq b
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq'.ne'
  let a (i : SimplexEdge K) : ZMod (n+1) := b' i
  have hval (i) : (a i).val = b' i := ZMod.val_natCast_of_lt (reduced_numerator_lt hq hq' (hb i) (he i))
  have ha : primitiveNumerator a := by simpa only [primitiveNumerator, hval] using hp
  have hn : n+1 ≤ ⌊Q⌋₊ := hle.trans (Nat.le_floor hqQ)
  refine ⟨n, mem_range.mpr (by omega), a, ?_, fun i ↦ ?_⟩
  · simpa [primitiveNumerators] using ha
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hnR : (0:ℝ) < (n+1:ℕ) := by exact_mod_cast hq'
  have hfra : ((b' i : ℝ) / (n+1:ℕ)) = (b i : ℝ)/q := by
    apply (div_eq_div_iff hnR.ne' hqR.ne').2
    exact_mod_cast he i
  have hcenter : rationalCenter a i = (((b i : ℝ)/q : ℝ) : UnitAddCircle) := by
    simp only [rationalCenter, hval, hfra]
  rw [hcenter, hβθ i, add_sub_cancel_left]
  have hnorm : ‖(θ i : UnitAddCircle)‖ ≤ |θ i| := QuotientAddGroup.norm_mk_le_norm
  calc
    _ ≤ _ := hnorm.trans (hθ i)
    _ ≤ (Q/R^2)/(n+1:ℕ) := div_le_div_of_nonneg_left (div_nonneg hQ (sq_nonneg R)) hnR
      (by exact_mod_cast hle)
    _ = rationalRadius (n+1) Q R := by rw [rationalRadius, div_div, mul_comm (R^2)]

/-- Bound the integral over a union of finite parameter boxes without requiring disjointness. -/
private theorem setIntegral_le_sum_cover {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {J : ι → Type*} (S : Finset ι) (A : (i : ι) → Finset (J i)) (M : Set X)
    (D : (i : ι) → J i → Set X) (F : X → ℝ) (hM : MeasurableSet M)
    (hD : ∀ i a, MeasurableSet (D i a)) (hF : Integrable F μ) (hpos : ∀ x, 0 ≤ F x)
    (hcover : ∀ x ∈ M, ∃ i ∈ S, ∃ a ∈ A i, x ∈ D i a) :
    (∫ x in M, F x ∂μ) ≤ ∑ i ∈ S, ∑ a ∈ A i, ∫ x in D i a, F x ∂μ := by
  classical
  let G (i : ι) (a : J i) := (D i a).indicator F
  have hint (i : ι) (a : J i) : Integrable (G i a) μ := hF.indicator (hD i a)
  have hG (i : ι) (a : J i) (x : X) : 0 ≤ G i a x := Set.indicator_nonneg (fun y _ ↦ hpos y) x
  have hGsum (i : ι) : Integrable (fun x ↦ ∑ a ∈ A i, G i a x) μ :=
    integrable_finsetSum _ fun a _ ↦ hint i a
  rw [← integral_indicator hM]
  calc
    _ ≤ ∫ x, ∑ i ∈ S, ∑ a ∈ A i, G i a x ∂μ := by
      apply integral_mono (hF.indicator hM) (integrable_finsetSum _ fun i _ ↦ hGsum i)
      intro x
      by_cases hx : x ∈ M
      · obtain ⟨i, hi, a, ha, hxD⟩ := hcover x hx
        rw [Set.indicator_of_mem hx]
        have he : F x = G i a x := (Set.indicator_of_mem hxD _).symm
        exact (he.le.trans (single_le_sum (fun b _ ↦ hG i b x) ha)).trans
          (single_le_sum (fun j _ ↦ sum_nonneg fun b _ ↦ hG j b x) hi)
      · rw [Set.indicator_of_notMem hx]
        exact sum_nonneg fun i _ ↦ sum_nonneg fun a _ ↦ hG i a x
    _ = _ := by
      rw [integral_finsetSum S (fun i _ ↦ hGsum i)]
      apply sum_congr rfl
      intro i _
      rw [integral_finsetSum (A i) (fun a _ ↦ hint i a)]
      exact sum_congr rfl fun a _ ↦ integral_indicator (hD i a)

/-- Haar integral over the major arcs bounded by Euclidean displacement integrals
over the primitive rational boxes at exactly the widths Q/(q R²). -/
theorem integral_torusMajorArcs_le_primitive_boxes {K : ℕ} {Q R : ℝ} (hQ : 0 ≤ Q)
    (hr : ∀ n ∈ range ⌊Q⌋₊, rationalRadius (n+1) Q R < 1/2)
    (F : UnitAddTorus (SimplexEdge K) → ℝ) (hF : Integrable F) (hpos : ∀ x, 0 ≤ F x) :
    (∫ β in torusMajorArcs Q R, F β) ≤ ∑ n ∈ range ⌊Q⌋₊,
      ∑ a ∈ primitiveNumerators (SimplexEdge K) n,
        ∫ θ in angleBox (rationalRadius (n+1) Q R),
          F ((fun i ↦ (θ i : UnitAddCircle)) + rationalCenter a) := by
  apply (setIntegral_le_sum_cover _ _ _ (fun n a ↦ torusChart (rationalCenter a) (rationalRadius (n+1) Q R))
    F (measurableSet_torusMajorArcs Q R) (fun _ _ ↦ measurableSet_torusChart _ _) hF hpos
    (fun β hβ ↦ mem_torusMajorArcs_primitive_cover hQ β hβ)).trans_eq
  apply sum_congr rfl
  intro n hn
  exact sum_congr rfl fun a _ ↦ integral_torusChart F (rationalCenter a) (hr n hn)

end
end LottTheorems.Simplex
