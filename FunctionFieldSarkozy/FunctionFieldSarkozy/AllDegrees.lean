import FunctionFieldSarkozy.Hayes
import Mathlib.Analysis.SpecificLimits.Normed

/-! Corollary 7.1 and Proposition 7.1 from the monic Hayes–Weil estimate. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N : ℕ}

theorem muOverPhi_le_one (r : K[X]) : |muOverPhi r| ≤ 1 := by
  rw [muOverPhi]
  split
  · rw [abs_prod]
    first | refine prod_le_one (fun _ _ => abs_nonneg _) ?_ | refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
    intro p hp
    split
    · have h : (2:ℝ) ≤ (Fintype.card K:ℝ)^p.natDegree := by
        exact_mod_cast (show 2 ≤ (Fintype.card K)^p.natDegree from
          Nat.one_lt_pow (mem_primes.mp hp).2.1.natDegree_pos.ne' Fintype.one_lt_card)
      rw [aLambda,abs_div,abs_neg,abs_one,abs_of_pos (by linarith),div_le_iff₀ (by linarith)]
      linarith
    · simp
  · simp

theorem primeError_zero_degree (χ ρ : AddChar K[X] ℂ) (r f : K[X]) (hf : f.natDegree = 0) :
    ‖primeError χ ρ r f‖ ≤ 1 := by
  have hh : lambdaPrime f = 0 := by simp [lambdaPrime,hf]
  rw [primeError,hh,Complex.ofReal_zero,zero_mul,zero_sub,norm_neg,norm_mul,
    polynomial_character_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact muOverPhi_le_one r

theorem absorb (C a : ℝ) {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) (hc : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C*N*q^((N:ℝ)*a) ≤ q^((N:ℝ)*(a+δ)) := by
  have hp : 0 < q := by linarith
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_rpow hq hδ)
  filter_upwards [ht.eventually_lt_const (by positivity : 0 < 1/C)] with N h
  rw [pow_one,div_lt_div_iff₀ (by positivity) hc,one_mul,mul_comm] at h
  rw [mul_add,rpow_add hp,mul_comm (C*(N:ℝ)),mul_comm (N:ℝ) δ,rpow_mul_natCast hp.le]
  exact mul_le_mul_of_nonneg_left h.le (by positivity)

theorem corollary_7_1 (h : TheoremF K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (χ ρ : AddChar K[X] ℂ) (r : K[X]), Approximation N χ ρ r →
      ‖fourier N lambdaPrime χ - (muOverPhi r:ℂ)*plain N (ρ*χ)‖ ≤
        (Fintype.card K:ℝ)^((N:ℝ)*(3/4+ε)) := by
  let q := (Fintype.card K:ℝ)
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0 < q := by linarith
  obtain ⟨A,hA,he⟩ := h (ε/2) (half_pos hε)
  let k := (Fintype.card Kˣ:ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have ht := absorb (1+2*k*(A+1)) (3/4+ε/2) hq (half_pos hε) (by positivity)
  filter_upwards [ht,eventually_ge_atTop 1] with N hu hN
  intro χ ρ r ha
  rw [show 3/4+ε/2+ε/2 = 3/4+ε by ring] at hu
  apply le_trans _ hu
  let V := q^((N:ℝ)*(3/4+ε/2))
  have hv : 1 ≤ V := one_le_rpow hq.le (by positivity)
  have hv' : 1 ≤ (A+1)*V := by nlinarith
  have h0 := primeError_zero_degree χ ρ r 0 natDegree_zero
  have hb (a : Kˣ) (n : ℕ) (hn : n ∈ range (N+1)) :
      ‖∑ f ∈ level K N n, primeError χ ρ r (f*C a.val)‖ ≤ (A+1)*V := by
    by_cases hn0 : n = 0
    · rw [hn0,level_zero,sum_singleton,one_mul]
      exact (primeError_zero_degree χ ρ r _ (natDegree_C _)).trans hv'
    simp only [primeError_scale]
    exact (he N n (Nat.pos_of_ne_zero hn0) (Nat.le_of_lt_succ (mem_range.mp hn))
      _ _ _ (scale_approximation ha a)).trans (by unfold V q; gcongr; linarith)
  have hh : fourier N lambdaPrime χ - (muOverPhi r:ℂ)*plain N (ρ*χ) =
      ∑ f ∈ box K N, primeError χ ρ r f := by
    simp only [primeError,plain,fourier,mul_sum,sum_sub_distrib]
  rw [hh,sum_degree]
  apply (norm_add_le _ _).trans
  have hs (a : Kˣ) (_ha : a ∈ univ) :
      ‖∑ n ∈ range (N+1), ∑ f ∈ level K N n, primeError χ ρ r (f*C a.val)‖ ≤
        ((N:ℝ)+1)*((A+1)*V) := by
    simpa using norm_sum_le_of_le (range (N+1)) (n:=fun _ => (A+1)*V) (hb a)
  have hh' := norm_sum_le_of_le univ (n:=fun _ => ((N:ℝ)+1)*((A+1)*V)) hs
  rw [sum_const,card_univ,nsmul_eq_mul] at hh'
  apply (add_le_add h0 hh').trans
  change 1+k*(((N:ℝ)+1)*((A+1)*V)) ≤ _
  rw [← mul_assoc k]
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ N*V + k*(2*N)*((A+1)*V) := by
      gcongr
      · exact one_le_mul_of_one_le_of_one_le hN' hv
      · linarith
    _ = _ := by unfold V; ring

theorem proposition_7_1 (h : TheoremF K) : Proposition71 K := by
  intro ε hε
  let q := (Fintype.card K:ℝ)
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0 < q := by linarith
  filter_upwards [corollary_7_1 h (half_pos hε),proposition_7_2 K (half_pos hε),
    absorb 2 (3/4+ε/2) hq (half_pos hε) (by norm_num),eventually_ge_atTop 2] with N hf hg ht hN
  intro χ
  obtain ⟨ρ,r,ha⟩ := approximation hN χ
  let M := (muOverPhi r:ℂ) * plain N (ρ*χ)
  have hh : fourier N (primeDifference N) χ =
      (fourier N lambdaPrime χ - M) - (fourier N (truncated aLambda (N/4)) χ - M) := by
    rw [sub_sub_sub_cancel_right]
    simp only [fourier,primeDifference,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  rw [hh]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (hf _ _ _ ha) (hg _ _ _ ha)).trans
  rw [show 3/4+ε/2+ε/2 = 3/4+ε by ring] at ht
  apply le_trans _ ht
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [show (2:ℝ) ≤ N by exact_mod_cast hN])
    (by positivity)

theorem theorem_1_upper_of_hayes_and_coefficients (hf : TheoremF K)
    (hc : PairCoefficientBound K) (hb : TripleCoefficientBound K) (ht : TripleTailBound K) :
    Upper K :=
  theorem_1_upper_of_prime_and_coefficients (proposition_7_1 hf) hc hb ht

end
end FunctionFieldSarkozy.Paper
