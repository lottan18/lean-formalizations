import GroupIntersective.TheoremA
import GroupIntersective.SieveDirect
import GroupIntersective.SparseFinish
import GroupIntersective.ExceptionalRepair

/-! §12, Proposition 5.1 and the passage to Theorem 1.1. The cube-full
Euler product needs ε < 6. For large parameters we use the proposition
at min(ε,1), which has a larger allowed modulus, smaller stopping
threshold and greater progression length. In §9 the exceptional-prime
product after (9.7) is bounded using (7.1) as in Extras.lemma_9_1. -/
noncomputable section
open Real Finset Polynomial Filter
namespace GroupIntersective

variable {h : ℤ[X]} {hi : IsIntersective h} {ε ε' : ℝ}

theorem Proposition_5_1.mono (hp : Proposition_5_1 hi ε) (he : 0 < ε) (he' : ε ≤ ε') :
    Proposition_5_1 hi ε' := by
  obtain ⟨K,hK⟩ := hp
  refine ⟨K,?_⟩
  intro X ℓ A hX hℓ hle hA hfree α ha hu
  have hx : 1 ≤ log X := (le_log_iff_exp_le (by linarith [K.hC])).mpr
    (by linarith [K.hC,exp_one_lt_d9])
  have hε : exponent ε' ≤ exponent ε :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hwin : (ℓ:ℝ) ≤ exp ((log X)^(modulusExponent ε)) := by
    apply hle.trans
    rw [modulusExponent_eq he,modulusExponent_eq (he.trans_le he')]
    exact exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hx (by linarith))
  rcases hK X ℓ A hX hℓ hwin hA hfree ha hu with hstop|hgo
  · exact Or.inl ⟨hstop.1,hstop.2.trans (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (rpow_le_rpow_of_exponent_le hx hε)
        (neg_nonpos.mpr K.hc.le)))⟩
  obtain ⟨q,n,x,hq,hn,hP,hinc⟩ := hgo
  refine Or.inr ⟨q,n,x,hq,hn,hP,?_⟩
  rcases hinc with h|⟨hc,j,hj,hj',hl,hgain⟩
  · exact Or.inl h
  have hL : 1 ≤ loss α := (le_log_iff_exp_le (by positivity)).mpr
    ((le_div_iff₀ ha).mpr (by nlinarith [K.hc',exp_one_lt_d9]))
  refine Or.inr ⟨hc,j,hj,hj',le_trans ?_ hl,hgain⟩
  apply mul_le_mul_of_nonneg_left _ (by linarith [K.hC])
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left
    (rpow_le_rpow_of_exponent_le hL (by linarith)) (neg_nonpos.mpr K.hD.le)) (by positivity)

theorem proposition_5_1_of_mass (hm : Lemma_10_1 hi)
    (he : 0 < ε) : Proposition_5_1 hi ε := by
  have hε : 0 < min ε 1 := lt_min he one_pos
  exact (proposition_5_1_of_sparse hi lemma_5_4 hm hε
    (Sparse.sparse_fourier hi hε ((min_le_right ε 1).trans_lt (by norm_num)))).mono hε
    (min_le_left ε 1)

theorem proposition_5_1_of_estimates (hk : 2 ≤ h.natDegree) (hs : PositiveShape h)
    (hw : Lemma_8_1) (h₁ : Theorem_B_i hi) (h₂ : Theorem_B_ii hi)
    (he : 0 < ε) : Proposition_5_1 hi ε := by
  obtain ⟨w,hw⟩ := hw
  have hA := Sieve.fundamentalLemma
  exact proposition_5_1_of_mass
    (lemma_10_1 hi hk hs hw lemma_5_4 hA h₂ (Extras.lemma_9_1 hi hk hs hw hA h₁)) he

theorem theorem_1_1_of_estimates (hw : Lemma_8_1)
    (hB : ∀ (h : ℤ[X]) (hi : IsIntersective h), 2 ≤ h.natDegree → PositiveShape h →
      Theorem_B_i hi ∧ Theorem_B_ii hi) : Theorem_1_1 := by
  apply theorem_1_1_of_proposition_5_1
  intro g hg hk hs e he
  obtain ⟨hb₁,hb₂⟩ := hB g hg hk hs
  exact proposition_5_1_of_estimates hk hs hw hb₁ hb₂ he

end GroupIntersective
