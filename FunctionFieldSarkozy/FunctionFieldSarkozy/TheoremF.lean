import FunctionFieldSarkozy.LargeCase

/-! The two cases in the proof of Theorem F. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {n N : ℕ}
  {χ ρ : AddChar K[X] ℂ} {r : K[X]}

theorem prime_bound (p : Pollack K) (w : Weil K) (hp : Principal K) (hg : GaussBound K)
    (hn : 0 < n) (hn' : n ≤ N) (ha : Approximation N χ ρ r) :
    ‖∑ f ∈ level K N n, primeError χ ρ r f‖ ≤
      (2*(Fintype.card K:ℝ)+4)*N*(Fintype.card K:ℝ)^((N:ℝ)*(3/4)) := by
  let q := (Fintype.card K:ℝ)
  let V := q^((N:ℝ)*(3/4))
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hq' : 0 < q := by linarith
  have hv : 1 ≤ V := one_le_rpow hq.le (by positivity)
  have hv' : 0 < V := by linarith
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (hn.trans_le hn')
  have h2 : (n:ℝ) ≤ N := by exact_mod_cast hn'
  have h3 : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have hb : q^(n/2+1) ≤ q*N*V := by
    rw [pow_succ']
    have he : q^(n/2) ≤ V := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hq.le (by linarith)
    exact mul_le_mul (le_mul_of_one_le_right hq'.le h1) he (by positivity) (by positivity)
  change _ ≤ (2*q+4)*N*V
  by_cases hd : r.natDegree ≤ n/2
  · have h4 : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    have he : q^((n:ℝ)-((n/2:ℕ):ℝ)/2) ≤ q*V := by
      unfold V
      rw [mul_comm q,← rpow_add_one hq'.ne']
      exact rpow_le_rpow_of_exponent_le hq.le (by linarith)
    refine (small_case p hn hn' ha hd).trans
      ((add_le_add (mul_le_mul h2 he (by positivity) (by positivity)) hb).trans ?_)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hv'.le]
  have h4 : 2*(r.natDegree:ℝ) ≤ N := by
    have hh := ha.degree
    exact_mod_cast (show 2*r.natDegree ≤ N by omega)
  have he : q^((r.natDegree:ℝ)/2) * (((r.natDegree:ℝ)+n) * q^((n:ℝ)/2)) ≤ 2*N*V := by
    rw [mul_left_comm,← rpow_add hq']
    exact mul_le_mul (by linarith) (rpow_le_rpow_of_exponent_le hq.le (by linarith))
      (by positivity) (by positivity)
  refine (large_case w hp hg hn hn' ha (lt_of_not_ge hd)).trans
    ((add_le_add (add_le_add he h4) hb).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg N),
    mul_nonneg (mul_nonneg hq'.le (Nat.cast_nonneg N)) hv'.le]

theorem theorem_F (p : Pollack K) (w : Weil K) (hp : Principal K) (hg : GaussBound K) :
    TheoremF K := by
  intro ε hε
  let q := (Fintype.card K:ℝ)
  let C := 2*q+4
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hc : 0 < C := by unfold C; linarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp (absorb C (3/4) hq hε hc)
  refine ⟨C*M+1,by positivity,?_⟩
  intro N n hn hn' χ ρ r ha
  refine (prime_bound p w hp hg hn hn' ha).trans ?_
  by_cases h : M ≤ N
  · exact (hM N h).trans (le_mul_of_one_le_left (by positivity) (by
      exact le_add_of_nonneg_left (by positivity)))
  exact mul_le_mul (le_trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (le_of_not_ge h)) hc.le) (le_add_of_nonneg_right zero_le_one))
      (rpow_le_rpow_of_exponent_le hq.le (by nlinarith)) (by positivity) (by positivity)

end
end FunctionFieldSarkozy.Paper.Hayes
