import Progressions.PrimeLattice

/-! The finite Euler product does not require any size restriction on
the integer translates. The size restriction is on cyclic end effects. -/
open Finset Real Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Progressions.Selberg
open PrimeBounds

def MainAll (w : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ K : ℕ, ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u < u₀ →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ {α : Type} [Fintype α], Fintype.card α ≤ K →
    ∀ b : ℕ, Nat.Coprime (Progressions.modulus w X) b →
    ∀ h : α → ℤ,
      let R := (size w X:ℝ)^u
      |main χ (Progressions.modulus w X) b R h - 1| ≤
        ε + A * (exp (A * badMass (level w X) (R ^ log R) h) - 1)


variable {w : ℝ}

theorem all_of_limit (hw : 0 < w) (hw' : w ≤ 1)
    (hlim : ∀ u : ℝ, 0 < u →
      Tendsto (fun X => ∫ v, component (pairAt w u X) v) atTop (𝓝 1) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X in atTop, Integrable (component (pairAt w u X)) ∧
        (∫ v, ‖component (pairAt w u X) v‖) ≤ C) :
    MainAll w χ := by
  intro K
  refine ⟨1,zero_lt_one,?_⟩
  intro u hu _
  obtain ⟨hl,C,hC,hi⟩ := hlim u hu
  obtain ⟨A,hA,ha⟩ := uniform_error (f:=fun X => component (pairAt w u X)) hC hi hl
    (Reference.level_grows hw) K
  refine ⟨A,hA,?_⟩
  intro ε he
  filter_upwards [ha ε he,cutoff_large hw hw' hu] with X hX hx
  intro α inst hK b hb h
  classical
  let R := rangeAt w u X
  let Z := R ^ Real.log R
  have hp : ∀ p ∈ smallPrimes Z, Nat.Prime p := fun _ hp => (mem_smallPrimes.mp hp).1
  have hc : ∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → p ∈ smallPrimes Z :=
    fun p h₁ h₂ => mem_smallPrimes.mpr ⟨h₁,h₂.trans hx.2.1⟩
  have hm := main_eq_integral cutoff inversion hx.1 hp hc (primorial (level w X)) b h
  have ht := hX hK _ _ (integrand_integrable ψ hx.1 hp (primorial (level w X)) b h)
    (badMass_nonneg _ _ h) (comparison hx.1 hK (hx.2.2.trans hx.2.1) hb h)
  rw [← hm,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at ht
  exact ht

theorem main_all {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) : MainAll w χ := by
  apply all_of_limit hw hw'
  intro u hu
  have hc : ∀ᶠ X in atTop, Continuous (pairAt w u X) := by
    filter_upwards [(range_grows hw hw' hu).eventually (eventually_gt_atTop 1)] with X hX
    exact windowCore_continuous hX _
  obtain ⟨A,_,ha⟩ := windowCore_bound hw hw' hu
  exact component_bounds hc ha (windowCore_limit hw hw' hu)

end Progressions.Selberg
