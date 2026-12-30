import FunctionFieldSarkozy.Ramanujan

/-! The two applications at the end of §6. The coefficient bounds used
for the proxy and for the major-arc test are unconditional. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N : ℕ}

namespace Series

def pair (K : Type*) [Field K] [Fintype K] (N : ℕ) :=
  (ramanujan aLambda (N/12) (-1 : K[X])).times (ramanujan aH (N/12) 0)

def triple (K : Type*) [Field K] [Fintype K] (N : ℕ) :=
  (ramanujan aLambda (N/4) (1 : K[X])).times (pair K N)

theorem pair_represents (K : Type*) [Field K] [Fintype K] (N : ℕ) :
    (pair K N).Represents (pairWeight N) := by
  intro f
  simpa only [pair,pairWeight,sub_eq_add_neg,add_zero] using
    times_represents (ramanujan_represents aLambda (N/12) (-1 : K[X]))
      (ramanujan_represents aH (N/12) 0) f

theorem triple_represents (K : Type*) [Field K] [Fintype K] (N : ℕ) :
    (triple K N).Represents (proxy N) := by
  intro f
  simpa only [triple,proxy,pairWeight,mul_assoc] using
    times_represents (ramanujan_represents aLambda (N/4) (1 : K[X])) (pair_represents K N) f

theorem pair_sparse (K : Type*) [Field K] [Fintype K] :
    Sparse (pair K) (fun N => N/12 + N/12) :=
  (ramanujan_sparse lambda_local_bound (-1 : K[X]) (fun N => N/12) (by intro N; omega)).times
    (ramanujan_sparse h_local_bound 0 (fun N => N/12) (by intro N; omega)) (by intro N; omega)

theorem triple_sparse (K : Type*) [Field K] [Fintype K] :
    Sparse (triple K) (fun N => N/4 + (N/12 + N/12)) :=
  (ramanujan_sparse lambda_local_bound (1 : K[X]) (fun N => N/4) (by intro N; omega)).times
    (pair_sparse K) (by intro N; omega)

/-- Coefficient extraction on the whole box. -/
theorem betaTrunc_eq {S : Series K} {A : ℝ}
    (hs : S.Represents (proxy N)) (hc : S.Controlled (N/4+(N/12+N/12)) A)
    (hN : 24 ≤ N) {ρ : AddChar K[X] ℂ} (hρ : Small (5*N/12+1) ρ) :
    betaTrunc N ρ = if ρ ∈ S.supp then S.c ρ else 0 := by
  have ha : OnArc N (5*N/12+1) ρ⁻¹ ρ := by
    obtain ⟨r,hr,hd,h⟩ := hρ
    exact ⟨r,hr,hd,h,by simp⟩
  have hd : N/4+N/12+N/12+(5*N/12+1)+1 < N := by omega
  have hp : plain N (ρ*ρ⁻¹) ≠ 0 := by
    rw [mul_inv_cancel,plain_one]
    exact pow_ne_zero _ (by exact_mod_cast (Fintype.card_ne_zero (α:=K)))
  apply mul_right_cancel₀ hp
  rw [← proposition_5_3 hd ha,fourier]
  simp only [hs _,sum_mul]
  rw [sum_comm]
  have he (θ) (hθ : θ ∈ S.supp) (hn : θ ≠ ρ) :
      ∑ f ∈ box K N, S.c θ * θ f * ρ⁻¹ f = 0 := by
    have hu := (hc θ hθ).1.small
    rw [← Nat.add_assoc] at hu
    have hh : ¬trivialOn N (θ*ρ⁻¹) := fun ht => hn (arc_separation hd ha hu ht)
    simp only [mul_assoc,← mul_sum,← AddChar.mul_apply]
    change S.c θ * plain N (θ*ρ⁻¹) = 0
    rw [lemma_3_7,if_neg hh,mul_zero]
  split
  next h =>
    rw [sum_eq_single_of_mem ρ h he,plain,mul_sum]
    exact sum_congr rfl (fun f _ => by rw [AddChar.mul_apply,mul_assoc])
  next h =>
    rw [zero_mul]
    exact sum_eq_zero fun θ hθ => he θ hθ (by rintro rfl; contradiction)

end Series

theorem pair_coefficient_bound (K : Type*) [Field K] [Fintype K] : PairCoefficientBound K := by
  intro ε hε
  let q := (Fintype.card K:ℝ)
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  have hp : 0 < q := by linarith
  filter_upwards [Series.pair_sparse K (ε/2) (half_pos hε),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/ε)] with N hh hN
  refine ⟨_,_,Series.pair_represents K N,?_⟩
  apply (Series.controlled_sum hh (by positivity)).trans
  rw [← rpow_natCast,← rpow_add (by positivity)]
  apply rpow_le_rpow_of_exponent_le hq
  have hd : (12:ℝ)*(↑(N/12 : ℕ)) ≤ N := by exact_mod_cast (show 12*(N/12) ≤ N by omega)
  push_cast
  linarith [(div_le_iff₀ hε).mp hN]

theorem triple_coefficient_bound (K : Type*) [Field K] [Fintype K] : TripleCoefficientBound K := by
  intro ε hε
  let q := (Fintype.card K:ℝ)
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  have hp : 0 < q := by linarith
  filter_upwards [Series.triple_sparse K ε hε,eventually_ge_atTop 24] with N hh hN
  intro D ρ hρ hn
  rw [Series.betaTrunc_eq (Series.triple_represents K N) hh hN hρ]
  split
  next h =>
    obtain ⟨hc,he⟩ := hh ρ h
    have hd : D ≤ (denom ρ).natDegree := le_of_not_gt
      (fun h' => hn ⟨_,hc.monic.ne_zero,h'.le,period_denom _⟩)
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hd) (norm_nonneg _)) he
  · rw [norm_zero]; positivity

theorem theorem_1_upper_of_hayes_and_tail (hf : TheoremF K) (ht : TripleTailBound K) :
    Upper K :=
  theorem_1_upper_of_hayes_and_coefficients hf (pair_coefficient_bound K)
    (triple_coefficient_bound K) ht

end
end FunctionFieldSarkozy.Paper
