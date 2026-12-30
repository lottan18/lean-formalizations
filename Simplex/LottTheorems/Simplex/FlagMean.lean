import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Transferring a two-height flag mean to the standard lattice
Lott–Magyar–Ponagandla, arXiv:2609.13126v4, Lemma B.3. The cited
mean value is S. Kim, "Mean value formulas on sublattices and flags of
the random lattice", Theorem 5, arXiv:2005.10874. The theorem below
performs the local averaging step for finite families of flags. Its
geometric input is a height-controlled injection on a positive-measure
neighborhood of the standard lattice.
-/
namespace LottTheorems.Simplex
open MeasureTheory
noncomputable section

/-- The averaging step in B.3. A two-height injection, an integrable count
and Kim's two-height mean imply a uniform fixed-lattice count, with the
constant given explicitly. Here p=d₂ and q=n−d₁. -/
theorem twoHeightFlagCount_of_mean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (Flag : X → Type*) (family : ∀ L, ℝ → ℝ → Finset (Flag L))
    (Z : X) (U : Set X) (hU : MeasurableSet U) (hμ : 0 < μ.real U)
    (p q : ℕ) {c₁ c₂ a : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hmean : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      Integrable (fun L => ((family L u v).card : ℝ)) μ ∧
      (∫ L, ((family L u v).card : ℝ) ∂μ) = a*u^p*v^q)
    (htransport : ∀ h₁ h₂ : ℝ, 1 ≤ h₁ → 1 ≤ h₂ → ∀ L ∈ U,
      Nonempty (↑(family Z h₁ h₂) ↪ ↑(family L (c₁*h₁) (c₂*h₂))))
    {h₁ h₂ : ℝ} (h₁' : 1 ≤ h₁) (h₂' : 1 ≤ h₂) :
    ((family Z h₁ h₂).card : ℝ) ≤ (a*c₁^p*c₂^q/μ.real U) * h₁^p*h₂^q := by
  classical
  let F (L : X) := ((family L (c₁*h₁) (c₂*h₂)).card : ℝ)
  have h₁p : 0 < h₁ := zero_lt_one.trans_le h₁'
  have h₂p : 0 < h₂ := zero_lt_one.trans_le h₂'
  obtain ⟨hi, hm⟩ := hmean (c₁*h₁) (c₂*h₂) (by positivity) (by positivity)
  have hlocal (L : X) (hL : L ∈ U) : ((family Z h₁ h₂).card : ℝ) ≤ F L := by
    obtain ⟨f⟩ := htransport h₁ h₂ h₁' h₂' L hL
    have h := Fintype.card_le_of_injective f f.injective
    simpa [F] using (show (Fintype.card ↑(family Z h₁ h₂) : ℝ) ≤
      (Fintype.card ↑(family L (c₁*h₁) (c₂*h₂)) : ℝ) by exact_mod_cast h)
  have hl := setIntegral_mono_on (μ := μ) (integrableOn_const) hi.integrableOn hU hlocal
  rw [setIntegral_const, smul_eq_mul] at hl
  have hfull : (∫ L in U, F L ∂μ) ≤ ∫ L, F L ∂μ :=
    setIntegral_le_integral hi (ae_of_all _ fun _ => Nat.cast_nonneg _)
  have hh := hl.trans (hfull.trans_eq hm)
  rw [mul_pow, mul_pow] at hh
  calc
    _ ≤ (a*c₁^p*c₂^q*h₁^p*h₂^q) / μ.real U :=
      (le_div_iff₀ hμ).mpr (by linarith only [hh])
    _ = _ := by ring

end
end LottTheorems.Simplex
