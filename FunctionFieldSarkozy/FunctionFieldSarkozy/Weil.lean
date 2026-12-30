import FunctionFieldSarkozy.Principal

/-! Theorem 1, upper bound, from the two external estimates in the
paper's proof of Theorem F. Both appear as explicit hypotheses. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

namespace Hayes

/-- The inequality (2.2) for nonprincipal Dirichlet characters.
The finite sum is over the proper positive divisors of n. -/
def Weil22 (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ r : K[X], r.Monic → ∀ ν : AddChar (U r) ℂ, ν ≠ 1 →
    ‖psi n ν‖ ≤ ((r.natDegree:ℝ)-1) * (Fintype.card K:ℝ)^((n:ℝ)/2) +
      ∑ k ∈ (range n).filter (fun k => 0 < k ∧ k ∣ n ∧ k ≤ n/2),
        (k:ℝ) * primeCount K k

theorem weil_of_22 (w : Weil22 K) : Weil K := by
  intro n hn r hr ν hν
  let T := (range n).filter (fun k => 0 < k ∧ k ∣ n ∧ k ≤ n/2)
  let q := (Fintype.card K:ℝ)
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  have hb : ∑ k ∈ T, (k:ℝ) * primeCount K k ≤ n * q^((n:ℝ)/2) := by
    refine (sum_le_sum (g:=fun _ => q^((n:ℝ)/2)) ?_).trans ?_
    · intro k hk
      obtain ⟨hk,_,hd⟩ := (mem_filter.mp hk).2
      have h : (k:ℝ)*primeCount K k ≤ q^k := by unfold q; exact_mod_cast (pnt K k hk).1
      refine h.trans ?_
      rw [← rpow_natCast]
      apply rpow_le_rpow_of_exponent_le hq
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (show k*2 ≤ n by omega)
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast ((card_le_card (filter_subset _ (range n))).trans_eq (card_range n))
  refine (w n hn r hr ν hν).trans ((add_le_add_right hb _).trans ?_)
  change ((r.natDegree:ℝ)-1) * q^((n:ℝ)/2) + n * q^((n:ℝ)/2) ≤ _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem theorem_F_of_pollack_and_weil (p : Pollack K) (w : Weil22 K) : TheoremF K :=
  theorem_F p (weil_of_22 w) (principal K) (lemma_3_5 K)

end Hayes

theorem theorem_1_upper_of_pollack_and_weil (h : ringChar K ≠ 2)
    (p : Hayes.Pollack K) (w : Hayes.Weil22 K) : Upper K :=
  theorem_1_upper_of_hayes h (Hayes.theorem_F_of_pollack_and_weil p w)

end
end FunctionFieldSarkozy.Paper
