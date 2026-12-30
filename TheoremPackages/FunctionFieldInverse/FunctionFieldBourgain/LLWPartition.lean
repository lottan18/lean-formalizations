import FunctionFieldBourgain.LLWKG
import FunctionFieldBourgain.LLWPrime

/-! # The divisor estimate and Lê–Liu–Wooley Lemma 2.4 -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] {g : F[X]} {k p : ℕ}

/-- The standard estimate for k^ω(g). Factors below degree D cost only
a constant, and all remaining factors together have degree ≤ deg g. -/
theorem divisor_bound (F : Type*) [Field F] [Fintype F]
    (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : F[X], g ≠ 0 →
      (k:ℝ)^(factors g).card ≤ C*(Fintype.card F:ℝ)^(δ*g.natDegree) := by
  have hq : 1 < (Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
  have hq' := zero_lt_one.trans hq
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt (k:ℝ) (Real.one_lt_rpow hq hδ)
  refine ⟨(k:ℝ)^(ball F D).card,by positivity,?_⟩
  intro g hg
  let S := factors g \ ball F D
  have hsub : factors g ⊆ ball F D ∪ S := by
    intro x hx
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun h => mem_sdiff.mpr ⟨hx,h⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have he : S.card * D ≤ g.natDegree := by
    have hh (l) (h : l ∈ S) : D ≤ l.natDegree := by
      by_contra! h'
      exact (mem_sdiff.mp h).2 (mem_ball.mpr (degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr h')))
    have hs : S ⊆ factors g := sdiff_subset
    have ht := (sum_le_sum hh).trans ((sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => Nat.zero_le _)).trans (degree_sum_le hg))
    rwa [sum_const,smul_eq_mul] at ht
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply (pow_le_pow_right₀ hk' hc).trans
  rw [pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hD.le S.card).trans
  rw [← pow_mul,Nat.mul_comm,← Real.rpow_mul_natCast hq'.le]
  exact Real.rpow_le_rpow_of_exponent_le hq.le
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) hδ.le)

theorem kg_partition (F : Type*) [Field F] [Fintype F] (p : ℕ) [CharP F p] :
    KGPartition F p := by
  intro k hk δ hδ
  have hk' := Nat.pos_of_ne_zero (show k ≠ 0 from fun h => hk (h.symm ▸ dvd_zero p))
  obtain ⟨C,hC,h⟩ := divisor_bound F hk' hδ
  refine ⟨C,hC,?_⟩
  intro g hg A hA
  obtain ⟨c,hcol,hkg⟩ := root_partition hk hg.ne_zero A hA
  exact ⟨k^(factors g).card,c,by rw [Nat.cast_pow]; exact h g hg.ne_zero,hcol,hkg⟩

/-- Lê–Liu–Wooley Theorem 3.1 with Theorem 2.5 as its sole remaining
external hypothesis. -/
theorem llw_of_mean_value [Fact p.Prime] [CharP F p] (V : MeanValue F p) :
    LLW F p := llw_of_inputs (prime_count F) (kg_partition F p) V

end FunctionFieldBourgain.LLWProof
