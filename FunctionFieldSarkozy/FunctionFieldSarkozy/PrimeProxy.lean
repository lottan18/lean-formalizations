import FunctionFieldSarkozy.MajorArcs

/-! §7. Pass from the prime-polynomial Fourier estimate to the proxy.
All inequalities below retain the actual shifts of the three factors. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N : ℕ}

def primeDifference (N : ℕ) (f : K[X]) := lambdaPrime f - truncated aLambda (N/4) f
def pairWeight (N : ℕ) (f : K[X]) := truncated aLambda (N/12) (f-1) * truncated aH (N/12) f

def Proposition71 (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ χ : AddChar K[X] ℂ,
    ‖fourier N (primeDifference N) χ‖ ≤ (Fintype.card K:ℝ)^((N:ℝ)*(3/4+ε))

/-- The L¹ estimate used at the end of the proof of Proposition 5.1.
It is the consequence of Lemma 6.2 and the divisor estimate for the pair. -/
def PairCoefficientBound (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∃ (S : Finset (AddChar K[X] ℂ)) (c : AddChar K[X] ℂ → ℂ),
      (∀ f, (pairWeight N f:ℂ) = ∑ θ ∈ S, c θ * θ f) ∧
      ∑ θ ∈ S, ‖c θ‖ ≤ (Fintype.card K:ℝ)^((N:ℝ)*(1/6+ε))

theorem polynomial_character_norm (χ : AddChar K[X] ℂ) (f : K[X]) : ‖χ f‖ = 1 := by
  let θ : AddChar K ℂ := ⟨fun a => χ (C a*f),by simp,by
    intros; rw [map_add,add_mul,AddChar.map_add_eq_mul]⟩
  simpa [θ] using θ.norm_apply 1

theorem shift_one (w : K[X] → ℝ) (N : ℕ) (χ : AddChar K[X] ℂ) :
    fourier N (fun f => w (f+1)) χ = χ (-1)*fourier N w χ := by
  unfold fourier
  rw [mul_sum]
  refine sum_nbij' (fun f => f+1) (fun f => f-1) ?_ ?_ ?_ ?_ ?_
  · exact fun f hf => mem_box.mpr (natDegree_add_le_of_degree_le (mem_box.mp hf) (by simp))
  · exact fun f hf => mem_box.mpr ((natDegree_sub_le f 1).trans (max_le (mem_box.mp hf) (by simp)))
  · intros; abel
  · intros; abel
  · intro f _
    rw [mul_left_comm,← AddChar.map_add_eq_mul,show -(1:K[X])+(f+1) = f by abel]

theorem weight_error (N : ℕ) (f : K[X]) :
    weight N f - proxy N f = primeDifference N (f+1) * pairWeight N f := by
  unfold weight proxy primeDifference pairWeight
  ring

theorem pair_transfer (S : Finset (AddChar K[X] ℂ)) (c : AddChar K[X] ℂ → ℂ)
    (he : ∀ f, (pairWeight N f:ℂ) = ∑ θ ∈ S, c θ * θ f) {B : ℝ}
    (h : ∀ θ : AddChar K[X] ℂ, ‖fourier N (primeDifference N) θ‖ ≤ B)
    (χ : AddChar K[X] ℂ) :
    ‖fourier N (weight N - proxy N) χ‖ ≤ (∑ θ ∈ S, ‖c θ‖)*B := by
  have hf : fourier N (weight N - proxy N) χ = ∑ θ ∈ S, c θ *
      fourier N (fun f => primeDifference N (f+1)) (θ*χ) := by
    simp only [fourier,Pi.sub_apply,weight_error,Complex.ofReal_mul,he,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun θ _ => sum_congr rfl ?_)
    intro f _
    rw [AddChar.mul_apply]
    ring
  rw [hf,sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum ?_
  intro θ _
  rw [norm_mul,shift_one,norm_mul,polynomial_character_norm,one_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem proposition_5_1_of_prime (h : Proposition71 K) (hc : PairCoefficientBound K)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Proposition51 K N ((Fintype.card K:ℝ)^((N:ℝ)*(1/12-η))) := by
  let q := (Fintype.card K:ℝ)
  have hq : 2 ≤ q := by unfold q; exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hp : 0 < q := by linarith
  have hq' : 1 ≤ q := by linarith
  filter_upwards [h (η/4) (by positivity),hc (η/4) (by positivity),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/η)] with N hb hs hh
  obtain ⟨S,c,he,hc⟩ := hs
  intro χ
  apply (pair_transfer S c he hb χ).trans
  calc
    _ ≤ q^((N:ℝ)*(1/6+η/4)) * q^((N:ℝ)*(3/4+η/4)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ q^N/(2*q^((N:ℝ)*(1/12-η))) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ q^((N:ℝ)*(1/6+η/4)) * q^((N:ℝ)*(3/4+η/4)) *
            (q*q^((N:ℝ)*(1/12-η))) := by gcongr
        _ = q^((N:ℝ)*(1/6+η/4)+(N:ℝ)*(3/4+η/4)+(1+(N:ℝ)*(1/12-η))) := by
          rw [rpow_add hp,rpow_add hp,rpow_add hp,rpow_one]
        _ ≤ _ := by
          rw [← rpow_natCast]
          exact rpow_le_rpow_of_exponent_le hq' (by linarith [(div_le_iff₀ hη).mp hh])

theorem estimates_of_prime_and_coefficients (hp : Proposition71 K)
    (hc : PairCoefficientBound K) (hb : TripleCoefficientBound K) (ht : TripleTailBound K) :
    AnalyticEstimates K := by
  intro η hη hη'
  exact (proposition_5_1_of_prime hp hc hη).and (arcs_of_coefficients hb ht hη hη')

theorem theorem_1_upper_of_prime_and_coefficients (hp : Proposition71 K)
    (hc : PairCoefficientBound K) (hb : TripleCoefficientBound K) (ht : TripleTailBound K) :
    Upper K :=
  theorem_1_upper_of_estimates (estimates_of_prime_and_coefficients hp hc hb ht)

end
end FunctionFieldSarkozy.Paper
