import FunctionFieldBourgain.Rational

/-! # Oscillatory sum bounds in Appendices B and C of arXiv:2605.28997v1

Write d = ord β + rn. For d < 0 the normalized estimate follows from
the trivial bound. We include these signed gaps explicitly. A vanishing
frequency has order −∞ and likewise only calls for the trivial bound.
-/
noncomputable section
namespace FunctionFieldBourgain.Arxiv
open Function Polynomial
open scoped ENNReal
variable {F : Type*} [Field F] [Fintype F] {ι : Type} [Fintype ι] {r : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The first nonzero digit of β occurs at the power d−m. -/
def ShiftedOrder (m : ℕ) (d : ℤ) (β : Torus F) :=
  ∃ j : ℕ, (j:ℤ)+d+1 = m ∧ Close j β ∧ ¬ Close (j+1) β

theorem ShiftedOrder.nonneg {m : ℕ} {d : ℤ} {β : Torus F}
    (h : ShiftedOrder m d β) (hd : 0 ≤ d) : CoeffGap m d.toNat β := by
  obtain ⟨j,hj,h,h'⟩ := h
  unfold CoeffGap
  rw [show m-(d.toNat+1) = j by omega,show m-d.toNat = j+1 by omega]
  exact ⟨h,h'⟩

theorem signed_decay {γ : ℝ} {A z : ℝ≥0∞}
    (hγ : 0 < γ) (hz : z ≤ threshold F γ) {n : ℕ} {β : ι → Torus F}
    (d : ℤ) (h : 0 ≤ d → ‖weyl r n β‖ₑ ≤ A*z^d.toNat) :
    ‖weyl r n β‖ₑ ≤ max 1 A * threshold F (γ*d) := by
  by_cases hd : 0 ≤ d
  · have he : (d:ℝ) = d.toNat := by exact_mod_cast (Int.toNat_of_nonneg hd).symm
    rw [he,threshold_pow]
    exact (h hd).trans (mul_le_mul' (le_max_right _ _) (pow_le_pow_left' hz _))
  · have hneg : (d:ℝ) < 0 := by exact_mod_cast lt_of_not_ge hd
    have hq : (1:ℝ≥0∞) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α:=F)
    have ht : 1 ≤ threshold F (γ*d) :=
      ENNReal.one_le_rpow hq (neg_pos.mpr (mul_neg_of_pos_of_neg hγ hneg))
    exact (weyl_le_one _ _ _).trans (one_le_mul_of_one_le_of_one_le (le_max_left _ _) ht)

/-- Proposition B.1. The Weyl sum is normalized by q⁻ⁿ. -/
theorem proposition_B_1 (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (hi : Injective r) (hr : ∀ i, 0 < r i) :
    ∃ (A : ℝ≥0∞) (c : ℝ), A ≠ ∞ ∧ 0 < c ∧
      ∀ (n : ℕ) (β : ι → Torus F) (i : ι), StarMax p r i →
        ∀ d : ℤ, ShiftedOrder (r i*n) d (β i) → d < n →
          ‖weyl r n β‖ₑ ≤ A * threshold F (c*d) := by
  obtain ⟨A,z,hA,hz,he⟩ := smallbeta_inverse (llw F p) hi hr
  obtain ⟨c,hc,hc'⟩ := decay_rate F hz
  refine ⟨max 1 A,c,by finiteness,hc,fun n β i hs d hd hn => ?_⟩
  apply signed_decay hc hc' d
  exact fun h => he _ _ (by omega) _ _ hs (hd.nonneg h)

/-- Corollary C.2, for every coordinate coprime to p in the given system. -/
theorem corollary_C_2 (F : Type*) [Field F] [Fintype F] [CharP F p]
    (hi : Injective r) (hr : ∀ i, 0 < r i) (hp : ∀ i, p.Coprime (r i)) :
    ∃ (A : ℝ≥0∞) (c : ℝ), A ≠ ∞ ∧ 0 < c ∧
      ∀ (n : ℕ) (β : ι → Torus F) (i : ι) (d : ℤ),
        ShiftedOrder (r i*n) d (β i) → 2*d < n →
          ‖weyl r n β‖ₑ ≤ A * threshold F (c*d) := by
  obtain ⟨A,z,hA,hz,he⟩ := smallbeta_inverse_ultimate hr (corollary_C_1 F p _ r hi hr hp)
  obtain ⟨c,hc,hc'⟩ := decay_rate F hz
  refine ⟨max 1 A,c,by finiteness,hc,fun n β i d hd hn => ?_⟩
  apply signed_decay hc hc' d
  exact fun h => he _ _ _ _ (hd.nonneg h) (by omega)

end FunctionFieldBourgain.Arxiv
