import FunctionFieldBourgain.ECContract
import FunctionFieldBourgain.EpsilonFree

/-! # The preliminary inverse theorem and Appendix C

The paper cites Lê–Liu–Wooley, Theorem 3.1. We follow its proof up to
the choice of moment. We first fix ε = 1/3, choose a common δ for the
finite set of exponents, and *then* choose the moment by finite iteration.
This avoids needing the sharp range of moment orders. Propositions B.2
and Theorem C.1 only use that fixed tolerance. Once C.1 is proved,
the full quantifier order of B.1 follows by absorbing a constant in εn.
-/
noncomputable section
namespace FunctionFieldBourgain
open LLWProof Filter Polynomial
open scoped Classical

/-- The instance of B.1 used in both B.2 and C.1. -/
theorem preliminary (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    Preliminary F p := by
  intro κ _ r hi hr
  obtain ⟨δ,hδ,hsmall,heps⟩ := parameter_choice (maxR_pos r) (by norm_num : (0:ℝ)<1/3)
  have hδ' : δ ≤ 1 := by
    have hm : (1:ℝ) ≤ maxR r := by exact_mod_cast maxR_pos r
    nlinarith
  obtain ⟨s,hs,B,hB,hmean⟩ := EC.high_moment F p r hδ hδ'
  refine ⟨1/(8*s),((2*s:ℕ):ℝ),by positivity,by positivity,?_⟩
  have ht : ∀ᶠ n : ℕ in atTop, ∀ i, StarMax p r i →
      ∀ (α : κ → Torus F) (η : ℝ), 0 ≤ η → η ≤ 1/(8*s)*n →
      threshold F η ≤ ‖weyl r n α‖ₑ →
        ∃ g : F[X], Reduced g (roundFrac (α i) g) ∧ (g.natDegree:ℝ) ≤ 1/3*n+(2*s:ℕ)*η ∧
          Accuracy (r i) n (1/3*n+(2*s:ℕ)*η) (α i) g := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun hstar => ?_))
    have hle : 2 * (r i:ℝ)*δ ≤ 2 * (maxR r:ℝ)*δ := by
      gcongr
      exact maxR_le r i
    exact approximate_moment (prime_count F) (kg_partition F p) hi hr hstar hs
      (by norm_num : (0:ℝ)<1/3) hδ (hle.trans hsmall) (hle.trans heps) hB (fun t _ => hmean t)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  exact ⟨N,fun n hn α η hη hη' hh i hs => hN n hn i hs α η hη hη' hh⟩

/-- Theorem C.1. -/
theorem epsilonfree (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    EpsilonFree F p :=
  epsilonfree_fixed (preliminary F p)

/-- Reduce a rational approximation without increasing the degree or
losing accuracy. This also applies when the accuracy condition is vacuous. -/
theorem Approx.reduced {F : Type*} [Field F] {k n : ℕ} {α : Torus F} {L M : ℝ}
    (h : Approx k n L α) (hLM : L ≤ M) :
    ∃ g : F[X], Reduced g (roundFrac α g) ∧ (g.natDegree:ℝ) ≤ M ∧ Accuracy k n M α g := by
  obtain ⟨u,hu,hd,ha⟩ := h
  let β := roundFrac α u
  have hh := roundFrac_killed α hu
  obtain ⟨g,hg⟩ := reduce hu hh
  have he := natDegree_le_of_dvd (hg.2.2 u hh) hu.ne_zero
  have hr : roundFrac α g = β := by
    apply LinearMap.ext
    intro f
    have hrem := degree_modByMonic_lt f hg.1
    rw [degree_eq_natDegree hg.1.ne_zero] at hrem
    have hu' : (f %ₘ g).degree < u.degree := by
      rw [degree_eq_natDegree hu.ne_zero]
      exact hrem.trans_le (WithBot.coe_le_coe.mpr he)
    have eq := (div_modByMonic_unique (f:=f %ₘ g) 0 (f %ₘ g) hu ⟨by simp,hu'⟩).2
    have heq : α (f %ₘ g) = β (f %ₘ g) := by simp [β,roundFrac,eq]
    change α (f %ₘ g) = β f
    have ht := congrArg β (modByMonic_add_div f g)
    rw [map_add,hg.2.1 _ (dvd_mul_right _ _),add_zero] at ht
    exact heq.trans ht
  refine ⟨g,hr.symm ▸ hg,(Nat.cast_le.mpr he).trans (hd.trans hLM),?_⟩
  intro x hx ht
  have hdg : (g.natDegree:ℝ) ≤ u.natDegree := Nat.cast_le.mpr he
  rw [accuracy_residue hu ha (mul_ne_zero hg.1.ne_zero hx)
    (by rw [natDegree_mul hg.1.ne_zero hx,Nat.cast_add]; linarith)]
  exact hg.2.1 _ (dvd_mul_right _ _)

/-- Theorem B.1 with c and C independent of ε. -/
theorem llw (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    LLW F p := by
  intro κ _ r hi hr
  obtain ⟨c,C,D,hc,hC,hD,N,h⟩ := epsilonfree F p _ r hi hr
  refine ⟨c,C,hc,hC,fun ε hε => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (D/ε)
  refine ⟨max N M,fun n hn α η hη hu hweyl i hs => ?_⟩
  apply (h n ((le_max_left _ _).trans hn) α η hη hu hweyl i hs).reduced
  have hc' : D/ε ≤ (n:ℝ) := hM.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  linarith [(div_le_iff₀ hε).mp hc']

end FunctionFieldBourgain
