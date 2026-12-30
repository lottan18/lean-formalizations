import FunctionFieldSarkozy.Outline

/-! Deduction of Theorem 1's upper estimate from Propositions 5.1, 5.2 and 5.4. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N : ℕ}

def asCharacter (ψ : AddChar K ℂ) (g : Frequencies K N) : AddChar K[X] ℂ :=
  ⟨fun f => phase ψ f g,zero_phase ψ g,fun a b => phase_add ψ a b g⟩

theorem cosine_eq (ψ : AddChar K ℂ) (w : K[X] → ℝ) (g : Frequencies K N) :
    cosineSum ψ w g = (fourier N w (asCharacter ψ g)).re := by
  simp only [cosineSum,fourier,Complex.re_sum,Complex.re_ofReal_mul]
  rfl

/-- The three remaining estimates at a common major arc cutoff.
D is the base-q logarithm of the allowed denominator size, rounded down. -/
def AnalyticEstimates (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/12 → ∀ᶠ N : ℕ in atTop,
    let L := (Fintype.card K:ℝ)^((N:ℝ)*(1/12-η))
    Proposition51 K N L ∧ ∃ D, N/4 + N/12 + N/12 + D + 1 < N ∧
      Proposition52 K N D L ∧ Proposition54 K N D L

theorem proposition_4_2_of_estimates (ψ : AddChar K ℂ) (h : AnalyticEstimates K) :
    Proposition42 ψ := by
  intro η hη hη'
  let q := (Fintype.card K:ℝ)
  have hq : 2 ≤ q := by unfold q; exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hp : 0 < q := by linarith
  have hq' : 1 ≤ q := by linarith
  refine ⟨1,one_pos,?_⟩
  filter_upwards [h (η/2) (half_pos hη) (by linarith),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/η)] with N hh hN
  let L := q^((N:ℝ)*(1/12-η))
  let L' := q^((N:ℝ)*(1/12-η/2))
  have hL : 1 ≤ L := one_le_rpow hq' (mul_nonneg (Nat.cast_nonneg N) (by linarith))
  have hL0 : 0 < L := by linarith
  have hL' : 0 < L' := by unfold L'; positivity
  have hcomp : q*L ≤ L' := by
    calc
      _ = q^(1+(N:ℝ)*(1/12-η)) := by rw [rpow_add hp,rpow_one]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hq' (by linarith [(div_le_iff₀ hη).mp hN])
  have he : q^(N+1)/L' ≤ q^N/L := by
    rw [pow_succ,div_le_div_iff₀ hL' hL0,mul_assoc]
    exact mul_le_mul_of_nonneg_left hcomp (by positivity)
  have hm : q^N ≤ q^(N+1)-q^(N+1)/L' := by
    have hh' : q^N/L ≤ q^N := div_le_self (by positivity) hL
    rw [pow_succ] at he ⊢
    nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ q^N by positivity)]
  obtain ⟨h₁,D,hd,h₂,h₄⟩ := hh
  obtain ⟨hcos,hz⟩ := transfer hL' hd h₁ h₂ h₄
  refine ⟨weight N,weight_support N,?_,?_⟩
  · intro g
    rw [cosine_eq]
    exact (neg_le_neg he).trans (hcos _)
  · rw [one_mul]
    exact hm.trans (hz.trans_eq (by simp [fourier]))

theorem theorem_1_upper_of_estimates (h : AnalyticEstimates K) : Upper K :=
  theorem_1_upper_of_42 (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K)
    (proposition_4_2_of_estimates _ h)

end
end FunctionFieldSarkozy.Paper
