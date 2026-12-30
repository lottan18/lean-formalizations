import GroupIntersective.RiceCost
import GroupIntersective.RicePrime
import GroupIntersective.RiceStationary

/-! # Complete sums on prime powers

Induct on the remaining exponent n-t, keeping the modulus p^n
fixed. The coefficient of the bound is max(1, deg(g mod p)).
At a stationary class of multiplicity r it is at most r after
restriction, so these coefficients sum to at most the old degree. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace GroupIntersective.Rice
variable {p n t k : ℕ} {a : ℤ} {f g : ℤ[X]}

theorem derivative_degree_bound (hp : p.Prime) (hk : 2 ≤ k) (hf : f.natDegree ≤ k)
    (hd : derivative f = C ((p:ℤ)^t) * g) :
    (red p g).natDegree + 1 ≤ k := by
  have h := natDegree_derivative f
  rw [hd,natDegree_C_mul (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))] at h
  have hmap : (red p g).natDegree ≤ g.natDegree := natDegree_map_le
  omega

theorem power_base (hw : FiniteFieldWeil) (hp : p.Prime) [NeZero p] (hk : 2 ≤ k)
    (hf : f.natDegree ≤ k) (hd : derivative f = C ((p:ℤ)^t) * g) (hg : red p g ≠ 0)
    (he : n < t + factOrd p k + 2) (ha : IsCoprime a ((p^n:ℕ):ℤ)) :
    ‖full f (p^n) a‖ ≤ cost p k n t := by
  by_cases ht : n ≤ t + 2*factOrd p k
  · exact (full_trivial _ _ _).trans (cost_trivial hp hk ht)
  have ho : factOrd p k = 0 := by omega
  have h : n = t+1 := by omega
  subst n
  apply (mul_le_mul_iff_of_pos_left (show (0:ℝ) < p by exact_mod_cast hp.pos)).mp
  exact (base_prime hw hp ho hf hd hg ha).trans (cost_prime hp hk t)

theorem power_bound (hw : FiniteFieldWeil) (hp : p.Prime) [NeZero p] (hk : 2 ≤ k)
    (hf : f.natDegree ≤ k) (hd : derivative f = C ((p:ℤ)^t) * g) (hg : red p g ≠ 0)
    (ha : IsCoprime a ((p^n:ℕ):ℤ)) (fuel : ℕ) (he : n ≤ t+fuel) :
    ‖full f (p^n) a‖ ≤ ((max 1 (red p g).natDegree:ℕ):ℝ) * cost p k n t := by
  induction fuel using Nat.strong_induction_on generalizing f g t with
  | ind fuel ih =>
    have hc := cost_nonneg p k n t
    by_cases hn : n < t + factOrd p k + 2
    · exact (power_base hw hp hk hf hd hg hn ha).trans
        (le_mul_of_one_le_left hc (by exact_mod_cast (le_max_left 1 (red p g).natDegree)))
    have hq : p ∣ p^n := dvd_pow_self _ (by omega)
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hdeg := derivative_degree_bound hp hk hf hd
    have hs := sum_multiplicities hp g
    apply (mul_le_mul_iff_of_pos_left hp0).mp
    rw [← Complex.norm_natCast p,← norm_mul,full_partition f hq a,Complex.norm_natCast]
    apply (norm_sum_le _ _).trans
    let r := fun x : ZMod p => rootMultiplicity x (red p g)
    apply le_trans (b:=∑ x : ZMod p, (r x:ℝ) * ((p:ℝ) * cost p k n t))
    · apply sum_le_sum
      intro x _
      by_cases hx : (p:ℤ) ∣ g.eval (x.val:ℤ)
      · have hr : 1 ≤ r x := by
          apply (rootMultiplicity_pos hg).mpr
          have hu := (cast_eval_iff g p x.val).mpr hx
          rw [Int.cast_natCast,ZMod.natCast_zmod_val] at hu
          exact hu
        have hrd : r x ≤ (red p g).natDegree := by
          apply le_trans _ hs
          exact single_le_sum (f:=r) (fun _ _ => Nat.zero_le _) (mem_univ x)
        obtain ⟨v,u,hv,hu,hne,hdu⟩ := branch_power hp hg (x.val:ℤ)
        rw [Int.cast_natCast,ZMod.natCast_zmod_val] at hv
        change v ≤ r x at hv
        have hb : (branch f p x.val).natDegree ≤ k := (branch_degree f hp _).le.trans hf
        have hh := ih (fuel-1) (by omega) hb (derivative_branch hd hu) hne (by omega)
        exact hh.trans (mul_le_mul (by exact_mod_cast max_le hr (hdu.trans hv))
          (cost_next hp hk (by omega : v+1 ≤ k) n t)
          (cost_nonneg _ _ _ _) (by positivity))
      · rw [nonstationary hp hf hd (by omega) ha _ hx]
        exact le_trans (by simp) (mul_nonneg (by positivity) (mul_nonneg hp0.le hc))
    · rw [← sum_mul,← Nat.cast_sum,mul_left_comm (p:ℝ)]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast hs.trans (le_max_right 1 _)) (mul_nonneg hp0.le hc)

end GroupIntersective.Rice
