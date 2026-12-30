import FunctionFieldBourgain.Error
import FunctionFieldBourgain.Main

/-! Assembly of the harmonic analysis. The only hypotheses used here are
the three decay estimates for the polynomial exponential sums. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function MeasureTheory
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {r : ι → ℕ}

def constant (q : ℕ) (E u A t B z : ℝ≥0∞) :=
  4 * (8 * errorConstant E u A t B z + modelConstant q B z) + 1

theorem constant_finite (q : ℕ) {E u A t B z : ℝ≥0∞} (hE : E ≠ ∞)
    (hu : u < 1) (hA : A ≠ ∞) (ht : t < 1) (hB : B ≠ ∞) (hz : z < 1) :
    constant q E u A t B z ≠ ∞ := by
  have h₁ : (1-z)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hz).ne'
  have hh (x : ℝ≥0∞) (h : x < 1) : sqrtE (1-x^2)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.inv_ne_top.mpr
      (tsub_pos_iff_lt.mpr (pow_lt_one₀ (by positivity) h (by decide))).ne')
  have h₂ := hh u hu
  have h₃ := hh t ht
  unfold constant modelConstant errorConstant
  finiteness

theorem finite_discrete (hr : ∀ i, 0 < r i) {E u A t B z : ℝ≥0∞}
    (hm : MinorDecay F r E u) (ho : OscillatoryDecay F r A t) (ha : GaussDecay F r B z)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) (τ : Times) (m : ℕ) :
    ∑' x, oscillation τ m (fun n => discreteAvg r g n x) ≤
      constant (Fintype.card F) E u A t B z * mass g := by
  let := countable_poly F
  let _ : MeasurableSpace (ι → F[X]) := ⊤
  let _ : MeasurableSingletonClass (ι → F[X]) := ⟨fun _ => trivial⟩
  let μ : Measure (ι → F[X]) := Measure.count
  have he : ∑' n, energy μ (discreteAvg r g (n+1) - majorModel r g (n+1)) ≤
      errorConstant E u A t B z * mass g := by
    simp only [energy,μ,lintegral_count]
    exact outermajorreduction hr hm ho ha hg
  have hb : OscBound μ (majorModel r g) (modelConstant (Fintype.card F) B z * mass g) := by
    intro τ m
    rw [show μ = Measure.count from rfl,lintegral_count]
    exact major_model_osc hr ha hg τ m
  have hh := equivalenceOscLemma (A:=discreteAvg r g) (B:=majorModel r g)
    (fun _ => (measurable_of_countable _).aemeasurable)
    (fun _ => (measurable_of_countable _).aemeasurable) he hb τ m
  rw [show μ = Measure.count from rfl,lintegral_count] at hh
  apply hh.trans
  rw [constant,add_mul,mul_assoc,add_mul,mul_assoc]
  exact le_self_add

theorem discrete_of_finite {C : ℝ≥0∞}
    (hf : ∀ (g : (ι → F[X]) → ℂ), HasFiniteSupport g → ∀ τ m,
      ∑' x, oscillation τ m (fun n => discreteAvg r g n x) ≤ C * mass g) :
    DiscreteOsc F r C := by
  intro g _ τ m
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let V := s.biUnion fun x => (ball F (τ.t m)).image fun f => x + momentCurve r f
  let u (x) := if x ∈ V then g x else 0
  have hu : HasFiniteSupport u := V.finite_toSet.subset fun x h => by
    by_contra hx
    exact h (if_neg hx)
  have hm : mass u ≤ mass g := ENNReal.tsum_le_tsum fun x => by
    unfold u
    split <;> simp
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (show 0 ≤ C by positivity))
  apply le_trans _ (hf u hu τ m)
  apply le_trans _ (ENNReal.sum_le_tsum s)
  apply le_of_eq
  refine sum_congr rfl fun x hx => osc_congr fun n hn => ?_
  unfold discreteAvg
  congr 1
  refine sum_congr rfl fun f h => ?_
  have hv : x+momentCurve r f ∈ V := mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨f,
    mem_ball.mpr ((mem_ball.mp h).trans_le (WithBot.coe_le_coe.mpr hn)),rfl⟩⟩
  exact (if_pos hv).symm

def Estimates (F : Type*) [Field F] [Fintype F] (r : ι → ℕ) :=
  ∃ E u A t B z : ℝ≥0∞, E ≠ ∞ ∧ u < 1 ∧ A ≠ ∞ ∧ t < 1 ∧ B ≠ ∞ ∧ z < 1 ∧
    MinorDecay F r E u ∧ OscillatoryDecay F r A t ∧ GaussDecay F r B z

def NumberTheory (F : Type*) [Field F] [Fintype F] (p : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (r : κ → ℕ), Function.Injective r →
    (∀ i, 0 < r i) → (∀ i, p.Coprime (r i)) → Estimates F r

theorem discrete_of_estimates {p : ℕ} (h : NumberTheory F p) : DiscreteTheorem F p := by
  intro κ _ r hi hr hc
  obtain ⟨E,u,A,t,B,z,hE,hu,hA,ht,hB,hz,hm,ho,ha⟩ := h _ _ hi hr hc
  exact ⟨constant (Fintype.card F) E u A t B z,by unfold constant; positivity,
    constant_finite _ hE hu hA ht hB hz,
    discrete_of_finite fun _ hg => finite_discrete hr hm ho ha hg⟩

theorem main_of_estimates {p : ℕ} [Fact p.Prime] [CharP F p] (P : ι → Polynomial F[X])
    (Ω : Type*) [MeasurableSpace Ω] (h : NumberTheory F p) : MainTheorem P Ω :=
  main_of_discrete _ _ (discrete_of_estimates h)

end FunctionFieldBourgain
