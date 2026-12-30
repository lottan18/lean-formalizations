import FunctionFieldBourgain.Transfer
import FunctionFieldBourgain.Maximal

/-! Main theorem, Sections 4–6. The single outstanding input here is
the discrete oscillation estimate. The constants C and D are the
squares of the two constants in Theorem 1.2. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset MeasureTheory Filter Topology
open scoped ENNReal
variable {F ι Ω : Type*} [Field F] [Fintype F] [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} {p : ℕ} [Fact p.Prime] [CharP F p]

def Conclusions (μ : Measure Ω) (g : Ω → ℂ) (f : ℕ → Ω → ℂ) (C D : ℝ≥0∞) : Prop :=
  OscBound μ f (C * energy μ g) ∧
  (∫⁻ x, maximal (fun n => f n x) ∂μ ≤ D * energy μ g) ∧
  (∀ᵐ x ∂μ, ∃ c : ℂ, Tendsto (fun n => f n x) atTop (𝓝 c)) ∧
  ∃ g₀ : Ω → ℂ, MemLp g₀ 2 μ ∧
    Tendsto (fun n => energy μ (fun x => f n x - g₀ x)) atTop (𝓝 0)

theorem conclusions_of_osc {G : Type*} [AddCommGroup G]
    (T : Action G μ) (P : F[X] → G) {C : ℝ≥0∞} (hC : C ≠ ∞)
    {g : Ω → ℂ} (hg : MemLp g 2 μ)
    (ho : OscBound μ (T.average P g) (C * energy μ g)) :
    Conclusions μ g (T.average P g) C (4*(8*C+1)) := by
  have hf := T.average_measurable P hg
  have he := (energy_lt.mp hg.2).ne
  have ha := osc_implies_ae hf (ENNReal.mul_ne_top hC he) ho
  have hm : ∫⁻ x, maximal (fun n => T.average P g n x) ∂μ ≤ 4*(8*C+1) * energy μ g := by
    apply (osc_maximal hf ho).trans
    rw [mul_assoc,add_mul,one_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (average_contraction T P hg 1) _)
      (by positivity)
  have hm' := hm.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by finiteness) he))
  obtain ⟨g₀,hg₀,_,hl⟩ := norm_convergence_of_ae hf hm'.ne ha
  exact ⟨ho,hm,ha,g₀,hg₀,hl⟩

/-- Discrete Theorem 6.1, with the constant outside the quantifiers
over the test functions and the partitions. -/
def DiscreteTheorem (F : Type*) [Field F] [Fintype F] (p : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (r : κ → ℕ), Function.Injective r →
    (∀ i, 0 < r i) → (∀ i, p.Coprime (r i)) →
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧ DiscreteOsc F r C

/-- Theorem 1.2, including all four conclusions. The constants depend
only on the field and on the polynomial tuple. -/
def MainTheorem (P : ι → Polynomial F[X]) (Ω : Type*) [MeasurableSpace Ω] : Prop :=
  ∃ C D : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧ 0 < D ∧ D ≠ ∞ ∧
    ∀ (μ : Measure Ω) [SigmaFinite μ] (T : Action (ι → F[X]) μ) (g : Ω → ℂ), MemLp g 2 μ →
      Conclusions μ g (T.average (evalCurve P) g) C D

theorem main_of_discrete (P : ι → Polynomial F[X]) (Ω : Type*) [MeasurableSpace Ω]
    (hd : DiscreteTheorem F p) : MainTheorem P Ω := by
  let r : exponents p (maxPower P) → ℕ := Subtype.val
  obtain ⟨C,hC,hC',hc⟩ := hd _ r Subtype.val_injective exponents_pos exponents_coprime
  refine ⟨C,4*(8*C+1),hC,hC',by positivity,by finiteness,?_⟩
  intro μ _ T g hg
  apply conclusions_of_osc T _ hC' hg
  obtain ⟨S,hS⟩ := normal_form (p:=p) T P
  rw [hS g]
  have he : energy μ (g ∘ T.act (constantPart P)) = energy μ g :=
    T.lintegral_act (constantPart P) (fun x => ‖g x‖ₑ^2)
  rw [← he]
  exact transfer S _ exponents_pos hc (hg.comp_measurePreserving (T.mp _))

end FunctionFieldBourgain
