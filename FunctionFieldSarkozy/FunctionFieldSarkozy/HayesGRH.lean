import FunctionFieldSarkozy.HayesPolynomial

/-!
The upper bound of Theorem 1 with the Riemann-hypothesis bound on the
zeros of the explicitly defined Hayes L-polynomials as the only remaining
external input. The Euler product and degree estimate are proved in Lean.
-/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset Real
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- Weil's bound for the nonprincipal Hayes L-polynomials. -/
def GRH (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ r : K[X], r.Monic → ∀ (ℓ : ℕ) (ν : AddChar (Classes r ℓ) ℂ), ν ≠ 1 →
    ∀ z : ℂ, (L ν).IsRoot z → ‖z⁻¹‖ ≤ Real.sqrt (Fintype.card K:ℝ)

theorem factorization {q : ℝ} {P : ℂ[X]} (h0 : P.eval 0 = 1)
    (hz : ∀ z : ℂ, P.IsRoot z → ‖z⁻¹‖ ≤ q) {d : ℕ} (hd : P.natDegree = d) :
    ∃ α : Fin d → ℂ, (∀ i, ‖α i‖ ≤ q) ∧ P = rootsProduct α := by
  induction d generalizing P with
  | zero =>
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,?_⟩
    have he := eq_C_of_natDegree_eq_zero hd
    rw [coeff_zero_eq_eval_zero,h0,map_one] at he
    simpa [rootsProduct] using he
  | succ d ih =>
    have hp : P ≠ 0 := fun h => by simp [h] at h0
    have hpd : P.degree ≠ 0 := by rw [degree_eq_natDegree hp,hd]; exact_mod_cast Nat.succ_ne_zero d
    obtain ⟨z,hr⟩ := IsAlgClosed.exists_root P hpd
    have hn : z ≠ 0 := by
      intro e
      subst z
      exact one_ne_zero (h0.symm.trans hr)
    obtain ⟨U,hu⟩ := dvd_iff_isRoot.mpr hr
    have hU : U ≠ 0 := fun he => hp (by rw [hu,he,mul_zero])
    let Q := C (-z) * U
    have hh : factor 1 z⁻¹ * C (-z) = X - C z := by
      rw [factor,pow_one,sub_mul,one_mul,map_neg]
      have he : C z⁻¹ * C z = 1 := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
      linear_combination X * he
    have he : P = factor 1 z⁻¹ * Q := by unfold Q; rw [hu,← mul_assoc,hh]
    have hQ : Q.eval 0 = 1 := by
      rw [he,eval_mul] at h0
      simpa [factor] using h0
    have hQd : Q.natDegree = d := by
      unfold Q
      rw [natDegree_C_mul (neg_ne_zero.mpr hn)]
      rw [hu,natDegree_mul (X_sub_C_ne_zero z) hU,natDegree_X_sub_C] at hd
      omega
    have hQr (w) (hw : Q.IsRoot w) : ‖w⁻¹‖ ≤ q := by
      apply hz
      rw [he,IsRoot,eval_mul,show Q.eval w = 0 from hw,mul_zero]
    obtain ⟨α,ha,hα⟩ := ih hQ hQr hQd
    refine ⟨Fin.cons z⁻¹ α,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hz z hr
      | succ i => simpa using ha i
    rw [rootsProduct,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    exact he.trans (congrArg (factor 1 z⁻¹ * ·) hα)

theorem inverse_roots_of_grh (w : GRH K) : InverseRootBound K := by
  intro r hr ℓ ν hν
  obtain ⟨α,ha,hα⟩ := factorization (L_zero hr hν) (w r hr ℓ ν hν) rfl
  refine ⟨(L ν).natDegree,α,L_degree hr hν,ha,?_⟩
  intro n
  rw [← hα]
  exact euler_product ν _ (L_coeff hr hν) n

theorem pollack_of_grh (w : GRH K) : Pollack K :=
  pollack_of_trace (trace_of_inverse_roots (inverse_roots_of_grh w))

theorem weil22_of_grh (w : GRH K) : Weil22 K :=
  weil22_of_trace (trace_of_inverse_roots (inverse_roots_of_grh w))

end
end FunctionFieldSarkozy.Paper.Hayes

namespace FunctionFieldSarkozy
open Filter Paper
variable {K : Type*} [Field K] [Fintype K]

theorem theorem_1_upper_D_of_grh (h : ringChar K ≠ 2)
    (w : Hayes.GRH K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (D K N:ℝ) ≤ C * (Fintype.card K : ℝ)^(((N:ℝ)+1)*(11/12+ε)) :=
  theorem_1_upper_D h (Hayes.pollack_of_grh w) (Hayes.weil22_of_grh w) hε

end FunctionFieldSarkozy
