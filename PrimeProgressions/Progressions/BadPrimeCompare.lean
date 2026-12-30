import Progressions.BadPrimeZetaLocal

/-! Uniform good-prime and bad-prime bounds for the local Selberg sum divided
by the corresponding product of local zeta quotients. -/

open Finset Real PrimeLattice.IndependentBases

noncomputable section
namespace Progressions.Selberg


open PrimeBounds
variable {α : Type} [DecidableEq α] {p : ℕ} {a c : α → ℂ}

theorem ζLocal_prod (hp : p.Prime) (ha : ∀ i, ‖a i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1)
    (S : Finset α) :
    ‖(∏ i ∈ S, ζLocal p (a i) (c i)) - 1‖ ≤ 32^S.card * (p:ℝ)⁻¹ ∧
    ‖(∏ i ∈ S, ζLocal p (a i) (c i)) - (1 + ∑ i ∈ S, linearTerm (a i) (c i) * (p:ℂ)⁻¹)‖ ≤
      32^S.card * ((p:ℝ)⁻¹)^2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,sum_insert hi,pow_succ]
    let z := ζLocal p (a i) (c i)
    let g := ∏ j ∈ S, ζLocal p (a j) (c j)
    let l := linearTerm (a i) (c i) * (p:ℂ)⁻¹
    let L := ∑ j ∈ S, linearTerm (a j) (c j) * (p:ℂ)⁻¹
    have h1 : ‖z-1‖ ≤ 8 * (p:ℝ)⁻¹ := ζLocal_first hp (ha i) (hc i)
    have h2 : ‖z-(1+l)‖ ≤ 8 * ((p:ℝ)⁻¹)^2 := ζLocal_second hp (ha i) (hc i)
    have h3 : ‖z‖ ≤ 5 := by
      have ht := norm_sub_norm_le z 1
      rw [norm_one] at ht
      linarith [inv_prime_le_half hp]
    have h4 : (1:ℝ) ≤ 32^S.card := one_le_pow₀ (by norm_num)
    constructor
    · change ‖z * g - 1‖ ≤ _
      rw [show z * g - 1 = z * (g-1) + (z-1) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      apply (add_le_add (mul_le_mul h3 ih.1 (norm_nonneg _) (by norm_num)) h1).trans
      linarith [mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (p:ℝ)⁻¹),
        show 0 ≤ (p:ℝ)⁻¹ by positivity]
    · change ‖z * g - (1+(l+L))‖ ≤ _
      rw [show z * g - (1+(l+L)) = (g-(1+L)) + ((z-1)*(g-1)+(z-(1+l))) by ring]
      apply (norm_add_le _ _).trans
      apply (add_le_add ih.2 (norm_add_le _ _)).trans
      rw [norm_mul]
      apply (add_le_add le_rfl (add_le_add (mul_le_mul h1 ih.1 (norm_nonneg _)
        (by positivity)) h2)).trans
      linarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg ((p:ℝ)⁻¹)),sq_nonneg ((p:ℝ)⁻¹)]

variable [Fintype α] {W b J : ℕ} {h : α → ℤ}

omit [DecidableEq α] in
theorem approximate_ne (hp : p.Prime) (ha : ∀ i, ‖a i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    approximate p a c ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => ζLocal_ne hp (ha i) (hc i)

omit [DecidableEq α] in
theorem approximate_inv (hp : p.Prime) (ha : ∀ i, ‖a i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖(approximate p a c)⁻¹‖ ≤ 8 ^ Fintype.card α := by
  rw [approximate,← prod_inv_distrib,norm_prod]
  simpa using prod_le_prod (s := univ) (fun i _ => norm_nonneg _) (fun i _ => ζLocal_inv hp (ha i) (hc i))

def cost (J : ℕ) := (2:ℝ) * 256^J

theorem cost_pos (J : ℕ) : 0 < cost J := by unfold cost; positivity

theorem good_comparison (hJ : Fintype.card α ≤ J) (hp : p.Prime)
    (hw : ¬ p ∣ W) (b : ℕ) (hh : ¬collide p h)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖localFactor W b h p a c / approximate p a c - 1‖ ≤ cost J * ((p:ℝ)⁻¹)^2 := by
  rw [div_sub' (approximate_ne hp ha hc),mul_one,div_eq_mul_inv,norm_mul,norm_sub_rev,
    localFactor_good hp hw b hh]
  apply (mul_le_mul (ζLocal_prod hp ha hc univ).2 (approximate_inv hp ha hc)
    (norm_nonneg _) (by positivity)).trans
  rw [card_univ,mul_right_comm,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold cost
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32*8) hJ).trans (by norm_num)

theorem bad_comparison (hJ : Fintype.card α ≤ J) (hp : p.Prime)
    (hw : ¬ p ∣ W) (b : ℕ) (h : α → ℤ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖localFactor W b h p a c / approximate p a c - 1‖ ≤ cost J * (p:ℝ)⁻¹ := by
  rw [div_sub' (approximate_ne hp ha hc),mul_one,div_eq_mul_inv,norm_mul]
  have hf := norm_sub_le_norm_sub_add_norm_sub (localFactor W b h p a c) 1 (approximate p a c)
  rw [norm_sub_rev 1] at hf
  apply (mul_le_mul (hf.trans (add_le_add (localFactor_bad hp hw b h ha hc)
    (ζLocal_prod hp ha hc univ).1)) (approximate_inv hp ha hc) (norm_nonneg _)
    (by positivity)).trans
  rw [card_univ,← add_mul,mul_right_comm,add_mul,← mul_pow,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [cost,two_mul]
  apply add_le_add
  · exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4*8)
      (by norm_num : (4:ℝ)*8 ≤ 256) _).trans (pow_le_pow_right₀ (by norm_num) hJ)
  · exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32*8)
      (by norm_num : (32:ℝ)*8 ≤ 256) _).trans (pow_le_pow_right₀ (by norm_num) hJ)

end Progressions.Selberg
