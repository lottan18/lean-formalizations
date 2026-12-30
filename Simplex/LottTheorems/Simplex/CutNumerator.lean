import LottTheorems.Simplex.BalancedCuts
import LottTheorems.Simplex.Finner
import LottTheorems.Simplex.Arithmetic
import Mathlib.Probability.Distributions.Uniform

/-! # The unit-coordinate numerator average (§8.5)

Every coefficient vector is indexed by the actual edges of the simplex.
A cut sees precisely its crossing coordinates. The weight uses the image of
the rectangular matrix with entries twice those coefficients.
-/

namespace LottTheorems.Simplex
noncomputable section
open scoped Classical
open Finset MeasureTheory
open scoped ENNReal

abbrev UnorderedSimplexEdge (K : ℕ) := ↥(simplexEdges K)
abbrev BalancedCut (K : ℕ) := ↥(balancedCuts K)

def cutCoordinates {K : ℕ} (C : BalancedCut K) : Finset (UnorderedSimplexEdge K) :=
  Finset.univ.filter fun e => e.val ∈ C.val

theorem balancedCut_weight_sum_at_edge {K : ℕ} (hK : 2 ≤ K) (e : UnorderedSimplexEdge K) :
    ∑ _C ∈ Finset.univ.filter (fun C : BalancedCut K => e ∈ cutCoordinates C),
      balancedCutWeight K = 1 := by
  simp only [Finset.sum_filter, cutCoordinates, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_coe_sort (balancedCuts K)
    (fun C : CrossingEdges K => if e.val ∈ C then balancedCutWeight K else 0)]
  simpa only [Finset.sum_filter] using balancedCut_exact_cover hK e.property

def cutSide {K : ℕ} (C : BalancedCut K) : VertexSet K :=
  (balancedCut_has_sides C.property).choose

theorem cutSide_card {K : ℕ} (C : BalancedCut K) : (cutSide C).card = K/2 :=
  (balancedCut_has_sides C.property).choose_spec.1

/-- The actual edge at a row and column, with the factor-of-two phase
coefficient supplied below. -/
def cutMatrixEdge {K : ℕ} (C : BalancedCut K) (i : cutSide C) (j : ↥((cutSide C)ᶜ)) :
    ↥(cutCoordinates C) := by
  have h := (balancedCut_has_sides C.property).choose_spec.2 i.val i.property j.val j.property
  exact ⟨⟨{i.val,j.val}, balancedCut_subset C.property h⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem cutCoordinates_card {K : ℕ} (C : BalancedCut K) :
    (cutCoordinates C).card = C.val.card := by
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro e _ f _ h
    exact Subtype.ext h
  · intro e he
    exact ⟨⟨e, balancedCut_subset C.property he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩

/-- Bijection identifying the crossing coefficients with rectangular matrix
entries. The two endpoints determine the row and column uniquely. -/
def cutMatrixEdgeEquiv {K : ℕ} (C : BalancedCut K) :
    (↥(cutSide C) × ↥((cutSide C)ᶜ)) ≃ ↥(cutCoordinates C) := by
  classical
  apply Equiv.ofBijective (fun ij => cutMatrixEdge C ij.1 ij.2)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    have hxy : ({x.1.val,x.2.val} : VertexSet K) = {y.1.val,y.2.val} :=
      congrArg (fun e : ↥(cutCoordinates C) => e.val.val) h
    have h₁ : x.1.val ∈ ({y.1.val,y.2.val} : VertexSet K) := by rw [← hxy]; simp
    have h₂ : x.2.val ∈ ({y.1.val,y.2.val} : VertexSet K)  := by rw [← hxy]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    apply Prod.ext <;> apply Subtype.ext
    · exact h₁.resolve_right fun e => Finset.mem_compl.mp y.2.property (e ▸ x.1.property)
    · exact h₂.resolve_left fun e => Finset.mem_compl.mp x.2.property (e ▸ y.1.property)
  · simp [Fintype.card_prod, cutCoordinates_card, balancedCut_card C.property,
      Finset.card_compl, cutSide_card]

def doubledCutMatrix {K : ℕ} {R : Type*} [Semiring R] (C : BalancedCut K)
    (a : ↥(cutCoordinates C) → R) : Matrix (cutSide C) ↥((cutSide C)ᶜ) R :=
  fun i j => 2*a (cutMatrixEdge C i j)

/-- The single-cut factor |im(2a_{S,T})|^(−τ). -/
def arithmeticCutFactor {K : ℕ} {R : Type*} [Fintype R] [CommRing R]
    (τ : ℝ) (C : BalancedCut K) (a : ↥(cutCoordinates C) → R) : ℝ≥0∞ :=
  (matrixImageCard (doubledCutMatrix C a) : ℝ≥0∞)^(-τ)

/-- Pin a unit coordinate on every cut crossed by that edge. -/
def pinnedCutFactor {K : ℕ} {R : Type*} [Fintype R] [CommRing R]
    (τ : ℝ) (e : UnorderedSimplexEdge K) (C : BalancedCut K) (a : ↥(cutCoordinates C) → R) : ℝ≥0∞ := by
  classical
  exact if h : e ∈ cutCoordinates C then
    if IsUnit (a ⟨e,h⟩) then arithmeticCutFactor τ C a else 0
    else arithmeticCutFactor τ C a

def modularNumeratorWeight {K : ℕ} {R : Type*} [Fintype R] [CommRing R]
    (τ : ℝ) (a : UnorderedSimplexEdge K → R) : ℝ≥0∞ :=
  ∏ C : BalancedCut K, (arithmeticCutFactor τ C fun e => a e.val)^(balancedCutWeight K)

/-- With the paper's moment exponent, this is exactly the geometric mean
of the complete cut operator factors in the major arc estimate. -/
theorem modularNumeratorWeight_paper {K d : ℕ} {R : Type*} [Fintype R] [CommRing R]
    (hK : 2 ≤ K) (a : UnorderedSimplexEdge K → R) :
    modularNumeratorWeight (balancedCutTau K d) a =
      ∏ C : BalancedCut K,
        (matrixImageCard (doubledCutMatrix C fun i => a i.val) : ℝ≥0∞)^
          (-((d : ℝ)/(2*((balancedCuts K).card : ℝ)))) := by
  unfold modularNumeratorWeight arithmeticCutFactor
  apply Finset.prod_congr rfl
  intro C _
  rw [← ENNReal.rpow_mul, neg_mul, balancedCutTau_mul_weight d hK]

/-- Distributing the unit indicator over its incident cuts recovers the
single global indicator multiplying the arithmetic weight. -/
theorem pinned_cut_product {K : ℕ} {R : Type*} [Fintype R] [CommRing R] (hK : 2 ≤ K)
    (τ : ℝ) (e : UnorderedSimplexEdge K) (a : UnorderedSimplexEdge K → R) [Decidable (IsUnit (a e))] :
    (∏ C : BalancedCut K, (pinnedCutFactor τ e C fun i => a i.val)^(balancedCutWeight K)) =
      if IsUnit (a e) then modularNumeratorWeight τ a else 0 := by
  classical
  by_cases hu : IsUnit (a e)
  · rw [if_pos hu]
    apply Finset.prod_congr rfl
    intro C _
    by_cases h : e ∈ cutCoordinates C <;> simp only [pinnedCutFactor, h, hu, dite_true,
      dite_false, if_true]
  · rw [if_neg hu]
    have hC : ∃ C : BalancedCut K, e ∈ cutCoordinates C := by
      by_contra! h
      have hs := balancedCut_weight_sum_at_edge hK e
      simp [h] at hs
    obtain ⟨C,h⟩ := hC
    apply Finset.prod_eq_zero (Finset.mem_univ C)
    simp only [pinnedCutFactor, dif_pos h, if_neg hu,
      ENNReal.zero_rpow_of_pos (balancedCutWeight_pos hK)]

/-- The primitive condition at a prime power is the union of the fixed-edge
unit conditions. This is the union bound in Lemma 8.5. -/
theorem modularNumerator_some_unit_le_sum {K : ℕ} {R : Type*} [Fintype R] [CommRing R]
    (τ : ℝ) (a : UnorderedSimplexEdge K → R) [DecidablePred (IsUnit : R → Prop)] :
    (if ∃ e, IsUnit (a e) then modularNumeratorWeight τ a else 0) ≤
      ∑ e, if IsUnit (a e) then modularNumeratorWeight τ a else 0 := by
  classical
  split
  · rename_i h
    obtain ⟨e,he⟩ := h
    simpa only [if_pos he] using
      (Finset.single_le_sum (f := fun i : UnorderedSimplexEdge K =>
        if IsUnit (a i) then modularNumeratorWeight τ a else 0)
        (fun _ _ => zero_le) (Finset.mem_univ e))
  · exact zero_le

/-- The Finner estimate for the fixed-edge term I_e in Lemma 8.5, over
the normalized counting probability on every edge coordinate. -/
theorem modularNumerator_unit_finner {K : ℕ} (hK : 2 ≤ K) {R : Type*}
    [Fintype R] [CommRing R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (τ : ℝ) (e : UnorderedSimplexEdge K) [DecidablePred (IsUnit : R → Prop)] :
    let μ := (PMF.uniformOfFintype R).toMeasure
    (∫⁻ a : UnorderedSimplexEdge K → R, if IsUnit (a e) then modularNumeratorWeight τ a else 0
      ∂Measure.pi (fun _ => μ)) ≤
    ∏ C : BalancedCut K, (∫⁻ z, pinnedCutFactor τ e C z
      ∂Measure.pi (fun _ : cutCoordinates C => μ))^(balancedCutWeight K) := by
  classical
  let μ := (PMF.uniformOfFintype R).toMeasure
  change (∫⁻ a : UnorderedSimplexEdge K → R, _ ∂Measure.pi (fun _ => μ)) ≤ _
  simp_rw [← pinned_cut_product hK τ e]
  exact product_finner_local (fun _ : UnorderedSimplexEdge K => μ) Finset.univ cutCoordinates
    (fun _ => balancedCutWeight K) (fun _ _ => (balancedCutWeight_pos hK).le)
    (balancedCut_weight_sum_at_edge hK) (pinnedCutFactor τ e) (fun _ _ => measurable_of_countable _)

end
end LottTheorems.Simplex
