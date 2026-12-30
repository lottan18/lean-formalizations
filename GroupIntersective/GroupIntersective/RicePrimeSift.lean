import GroupIntersective.RiceSifted
import GroupIntersective.RicePrime

/-! # The square-root estimate at a sifted prime

When γ = 1, excluding the derivative roots costs at most k−1
terms. For p > k the unreduced sum is bounded by Weil. -/
noncomputable section
open Polynomial Finset Real
open scoped Classical
namespace GroupIntersective.Rice
variable {p k : ℕ} {a : ℤ} {f : ℤ[X]} {U : ℝ}

theorem guard_prime (hp : p.Prime) (hu : (p:ℝ) ≤ U) (hg : gamma f p = 1)
    (x : ℤ) : Wq f U p x ↔ ¬ (p:ℤ) ∣ (derivative f).eval x := by
  have hh := guard_iff (f:=f) (U:=U) (n:=1) hp x
  simpa only [hg,pow_one,dvd_refl,hu,true_implies] using hh

theorem exclusion (hp : p.Prime) [NeZero p] (hu : (p:ℝ) ≤ U)
    (hf : 2 ≤ f.natDegree) (hg : gamma f p = 1) (a : ℤ) :
    ‖completeSum f U a p - full f p a‖ ≤ (f.natDegree:ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  let g := red p (derivative f)
  have hn : g ≠ 0 := by
    intro he
    have h := gamma_spec hf hp
    rw [hg,pow_one] at h
    apply h
    intro x
    rw [← cast_eval_iff]
    change g.eval _ = 0
    rw [he,eval_zero]
  rw [completeSum_eq,full,total,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ x : ZMod p, if x ∈ g.roots.toFinset then (1:ℝ) else 0)
  · apply sum_le_sum
    intro x _
    rw [residueTerm,guard_prime hp hu hg]
    by_cases h : (p:ℤ) ∣ (derivative f).eval (x.val:ℤ)
    · have hr : x ∈ g.roots.toFinset := by
        apply Multiset.mem_toFinset.mpr
        apply (mem_roots hn).mpr
        have hv := (cast_eval_iff _ _ _).mpr h
        rw [Int.cast_natCast,ZMod.natCast_zmod_val] at hv
        exact hv
      simp only [not_true_eq_false,h,if_false,hr,if_true,zero_sub,norm_neg,phase,character,e_norm,le_refl]
    · rw [if_pos h,phase,sub_self,norm_zero]
      split <;> norm_num
  · rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    have hdeg : g.natDegree ≤ f.natDegree := natDegree_map_le.trans
      ((natDegree_derivative f).le.trans (Nat.sub_le _ _))
    exact_mod_cast g.roots.toFinset_card_le.trans ((card_roots' g).trans hdeg)

theorem sifted_prime (hw : FiniteFieldWeil) (hp : p.Prime) (hu : (p:ℝ) ≤ U)
    (hf : 2 ≤ f.natDegree) (hg : gamma f p = 1) (hkp : f.natDegree < p)
    (ha : IsCoprime a (p:ℤ)) :
    ‖completeSum f U a p‖ ≤ (2*f.natDegree:ℝ)*sqrt p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hn : red p (derivative f) ≠ 0 := by
    intro he
    have h := gamma_spec hf hp
    rw [hg,pow_one] at h
    apply h
    intro x
    rw [← cast_eval_iff]
    change (red p (derivative f)).eval _ = 0
    rw [he,eval_zero]
  have hs : (1:ℝ) ≤ sqrt p := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
  apply (norm_le_norm_sub_add _ (full f p a)).trans
  apply (add_le_add (exclusion hp hu hf hg a) (prime_weil hw hp hkp le_rfl hn ha)).trans
  nlinarith [le_mul_of_one_le_right (show (0:ℝ) ≤ f.natDegree by positivity) hs]

end GroupIntersective.Rice
