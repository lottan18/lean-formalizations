import GroupIntersective.Fundamental

/-! Appendix A. The dimension condition (A.1) and the exceptional
prime factors in J_d, uniformly in the auxiliary index. -/
noncomputable section
open Finset Polynomial Real
open scoped Classical
namespace GroupIntersective.Sieve

variable {h : ℤ[X]} (hi : IsIntersective h)

theorem equation_A_1 (hk : 2 ≤ h.natDegree) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ (U : ℝ) (q : ℕ) (z : ℝ),
      Dimension (g (auxiliary hi ℓ) U q) ((h.natDegree-1:ℕ):ℝ) A z := by
  obtain ⟨R,hR,hc⟩ := local_product_bound hi hk
  let k := h.natDegree-1
  let A := max 1 (R * weightConstant k)
  refine ⟨A,le_max_left _ _,?_⟩
  intro ℓ hℓ U q z w hw hwz
  let f := auxiliary hi ℓ
  have hd : 2 ≤ f.natDegree := by unfold f; rwa [auxiliary_degree hi hℓ]
  let t := below z \ below w
  let s := t.filter (active f U q)
  have hs : ∀ p ∈ s, p.Prime ∧ w ≤ (p:ℝ) ∧ (p:ℝ) ≤ z := by
    intro p hp
    obtain ⟨hz,hw⟩ := mem_sdiff.mp (mem_filter.mp hp).1
    obtain ⟨hpr,hpz⟩ := mem_below.mp hz
    exact ⟨hpr,le_of_not_gt fun hx => hw (mem_below.mpr ⟨hpr,hx⟩),hpz.le⟩
  have hs' : below w ⊆ below z := by
    intro p hp
    obtain ⟨hpr,hl⟩ := mem_below.mp hp
    exact mem_below.mpr ⟨hpr,hl.trans_le hwz⟩
  have hprod : V (g f U q) z = (∏ p ∈ s, localFactor f p) * V (g f U q) w := by
    rw [V,V,← prod_sdiff (f:=fun p => 1 - g f U q p) hs']
    congr 1
    rw [show s = t.filter (active f U q) from rfl,prod_filter]
    apply prod_congr rfl
    intro p _
    unfold g localFactor
    split <;> simp
  have hM := modelProduct_pos hk s
  have hPu : 0 < ∏ p ∈ s, localFactor f p := prod_pos fun p hp => localFactor_pos hd (hs p hp).1
  have hl := log_pos (show 1 < w by linarith)
  have hz := log_pos (show 1 < z by linarith)
  have h1 : 1 ≤ A * (log z / log w)^k * ∏ p ∈ s, localFactor f p := by
    have ht := modelProduct_bound hw hwz hk hs
    have hu := hc ℓ hℓ s (fun p hp => (hs p hp).1)
    rw [← one_div,div_le_iff₀ hM] at ht
    have hC := weightConstant_pos k
    calc
      1 ≤ weightConstant k * (log z / log w)^k * modelProduct h.natDegree s := ht
      _ ≤ weightConstant k * (log z / log w)^k * (R * ∏ p ∈ s, localFactor f p) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = R * weightConstant k * (log z / log w)^k * ∏ p ∈ s, localFactor f p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hPu.le
  rw [Real.rpow_natCast,hprod,← mul_assoc]
  exact le_mul_of_one_le_left (V_bounds hd U q w).1.le h1

theorem J_bound (hk : 2 ≤ h.natDegree) :
    ∃ B : ℕ, 0 < B ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ∏ p ∈ s, j (auxiliary hi ℓ) p ≤ B * (h.natDegree-1)^s.card := by
  obtain ⟨B,hB,hg⟩ := equation_7_1 hi hk
  refine ⟨B^2,by positivity,?_⟩
  intro ℓ hℓ s hs
  let f := auxiliary hi ℓ
  have he : f.natDegree = h.natDegree := auxiliary_degree hi hℓ
  have hd : 2 ≤ f.natDegree := he.symm ▸ hk
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hg ℓ hℓ s hs) 2))
  rw [← prod_pow,← prod_const,← prod_mul_distrib]
  apply prod_le_prod'
  intro p hp
  by_cases hx : gamma f p = 1
  · have hj := (le_min_iff.mp (j_prime hd (hs p hp) hx)).1
    simp only [f] at hx hj
    rw [hx,Nat.sub_self,pow_zero,one_pow,one_mul,← he]
    exact hj
  · have h1 := gamma_pos f p
    refine (j_lt hd (hs p hp)).le.trans ((pow_le_pow_right₀ (hs p hp).one_le
      (show gamma f p ≤ (gamma f p - 1) * 2 by omega)).trans ?_)
    rw [pow_mul]
    exact Nat.le_mul_of_pos_right _ (by omega)

end GroupIntersective.Sieve
