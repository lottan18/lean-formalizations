import GroupIntersective.PrimeProduct

/-! Lemma 6.4 and the local comparison in Appendix A.
At the finitely many exceptional primes we only need the strict
inequality j < p^γ, just as in the argument for (A.3). -/
noncomputable section
open Real Finset Polynomial
namespace GroupIntersective

theorem localFactor_lower {f : ℤ[X]} (hd : 2 ≤ f.natDegree) {p : ℕ} (hp : p.Prime) :
    1 ≤ (p:ℝ)^gamma f p * localFactor f p := by
  have h0 := hp.pos
  have h1 : (j f p:ℝ) + 1 ≤ (p:ℝ)^gamma f p := by exact_mod_cast j_lt hd hp
  rw [localFactor,mul_sub,mul_one,mul_div_cancel₀ _ (by positivity)]
  linarith

private theorem local_comparison {f : ℤ[X]} (hd : 2 ≤ f.natDegree) {p : ℕ} (hp : p.Prime) :
    (if f.natDegree ≤ p then 1 - ((f.natDegree-1:ℕ):ℝ)/p else 1) ≤
      (if p < f.natDegree then (p:ℝ) else 1) *
        ((p:ℝ)^(gamma f p - 1))^2 * localFactor f p := by
  have ht := localFactor_lower hd hp
  have hv := localFactor_pos hd hp
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  by_cases he : gamma f p = 1
  · rw [he] at ht ⊢
    rw [pow_one] at ht
    simp only [Nat.sub_self,pow_zero,one_pow,mul_one]
    rcases lt_or_ge p f.natDegree with hl | hl
    · rwa [if_neg hl.not_ge,if_pos hl]
    rw [if_pos hl,if_neg hl.not_gt,one_mul,localFactor,he,pow_one]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (by exact_mod_cast (le_min_iff.mp (j_prime hd hp he)).1) (by positivity)) _
  have hg := gamma_pos f p
  calc
    _ ≤ 1 := by split; exact sub_le_self _ (by positivity); exact le_rfl
    _ ≤ _ := ht
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hv.le
      rw [← pow_mul]
      exact (pow_le_pow_right₀ hp' (show gamma f p ≤ (gamma f p - 1) * 2 by omega)).trans
        (le_mul_of_one_le_left (by positivity) (by split <;> linarith))

def modelProduct (k : ℕ) (s : Finset ℕ) :=
  ∏ p ∈ s with k ≤ p, (1 - ((k-1:ℕ):ℝ) / p)

theorem modelProduct_pos {k : ℕ} (hk : 2 ≤ k) (s : Finset ℕ) : 0 < modelProduct k s :=
  prod_pos fun _ hp => weight_pos (by have := (mem_filter.mp hp).2; omega)

theorem modelProduct_bound {s : Finset ℕ} {w z : ℝ} (hw : 2 ≤ w) (hz : w ≤ z)
    {k : ℕ} (hk : 2 ≤ k) (hs : ∀ p ∈ s, p.Prime ∧ w ≤ (p:ℝ) ∧ (p:ℝ) ≤ z) :
    (modelProduct k s)⁻¹ ≤ weightConstant (k-1) * (log z / log w)^(k-1) := by
  rw [modelProduct,← prod_inv_distrib]
  exact weighted_interval hw hz (fun p hp => hs p (mem_filter.mp hp).1)
    fun p hp => by have := (mem_filter.mp hp).2; omega

theorem local_product_bound {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree) :
    ∃ R : ℝ, 0 < R ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      modelProduct h.natDegree s ≤ R * ∏ p ∈ s, localFactor (auxiliary hi ℓ) p := by
  obtain ⟨B,hB,hg⟩ := equation_7_1 hi hk
  let k := h.natDegree
  have hk' : 1 ≤ k := by dsimp [k]; omega
  refine ⟨(k:ℝ)^k * (B:ℝ)^2, by positivity,?_⟩
  intro ℓ hℓ s hs
  let f := auxiliary hi ℓ
  have he : f.natDegree = k := auxiliary_degree hi hℓ
  have hd : 2 ≤ f.natDegree := he.symm ▸ hk
  have hsmall : ∏ p ∈ s with p < k, (p:ℝ) ≤ (k:ℝ)^k := by
    have ht : (s.filter (· < k)) ⊆ range k :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    have hc := card_le_card ht
    rw [card_range] at hc
    have hx : ∏ p ∈ s with p < k, p ≤ k^k :=
      (prod_le_pow_card _ _ _ (fun _ hp => (mem_filter.mp hp).2.le)).trans
        (pow_le_pow_right₀ hk' hc)
    have ht' := (Nat.cast_le (α:=ℝ)).mpr hx
    rw [Nat.cast_prod,Nat.cast_pow] at ht'
    exact ht'
  have hb : ∏ p ∈ s, (p:ℝ)^(gamma f p - 1) ≤ (B:ℝ) := by
    exact_mod_cast hg ℓ hℓ s hs
  have hc := fun p hp => local_comparison hd (hs p hp)
  simp only [he] at hc
  rw [modelProduct,prod_filter]
  apply (prod_le_prod₀ _ hc).trans
  · rw [prod_mul_distrib,prod_mul_distrib,prod_pow,← prod_filter]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hsmall (pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity)) hb 2)
        (sq_nonneg _) (by positivity))
      (prod_nonneg fun _ hp => (localFactor_pos hd (hs _ hp)).le)
  · intro p hp
    split
    · exact (weight_pos (by dsimp [k] at *; omega)).le
    · exact zero_le_one

theorem lemma_6_4 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree) :
    ∃ R : ℝ, 0 < R ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ U : ℝ, 2 ≤ U →
      modelProduct h.natDegree (smallPrimes U) ≤
          R * ∏ p ∈ smallPrimes U, localFactor (auxiliary hi ℓ) p ∧
      ((log U)^(h.natDegree-1))⁻¹ ≤
          (weightConstant (h.natDegree-1) / (log 2)^(h.natDegree-1)) *
          modelProduct h.natDegree (smallPrimes U) := by
  obtain ⟨R,hR,hc⟩ := local_product_bound hi hk
  refine ⟨R,hR,?_⟩
  intro ℓ hℓ U hU
  have hs : ∀ p ∈ smallPrimes U, p.Prime ∧ (2:ℝ) ≤ p ∧ (p:ℝ) ≤ U := by
    intro p hp
    obtain ⟨hpr,hpU⟩ := mem_smallPrimes.mp hp
    exact ⟨hpr,by exact_mod_cast hpr.two_le,hpU⟩
  refine ⟨hc ℓ hℓ _ (fun _ hp => (hs _ hp).1),?_⟩
  have hb := modelProduct_bound (le_refl 2) hU hk hs
  rw [div_pow] at hb
  have hpos := modelProduct_pos hk (smallPrimes U)
  have hl := log_pos (show 1 < U by linarith)
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  rw [← one_div] at hb ⊢
  rw [div_le_iff₀ hpos] at hb
  rw [div_le_iff₀ (by positivity)]
  convert hb using 1
  ring

end GroupIntersective
