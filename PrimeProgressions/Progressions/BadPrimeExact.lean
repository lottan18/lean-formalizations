import Progressions.BadPrimeLocal

/-! The first-order expansion of the exact local sum at a good prime.
At a bad prime retain a uniform O(1/p) error, including repeated shifts. -/

open Finset Real PrimeLattice.IndependentBases

noncomputable section
namespace Progressions.Selberg

variable {α : Type} [Fintype α] [DecidableEq α] {W b p : ℕ} {h : α → ℤ}

def term (a c : α → ℂ) (S T : Finset α) := (∏ i ∈ S, -a i) * (∏ i ∈ T, -c i)

theorem empty_sum (a c : α → ℂ) :
    (∑ S : Finset α, ∑ T : Finset α,
      term a c S T * (if S ∪ T = ∅ then 1 else 0)) = 1 := by
  simp only [union_eq_empty,ite_and,mul_ite,mul_one,mul_zero]
  simp [term]

omit [Fintype α] in
theorem union_single (S T : Finset α) (i : α) (z : ℂ) :
    (if S ∪ T = {i} then z else 0) =
      (if S = ∅ ∧ T = {i} then z else 0) +
      (if S = {i} ∧ T = ∅ then z else 0) +
      (if S = {i} ∧ T = {i} then z else 0) := by
  by_cases hs : S ⊆ {i}
  · rcases subset_singleton_iff.mp hs with rfl|rfl
    · simp
    · by_cases ht : T ⊆ {i}
      · rcases subset_singleton_iff.mp ht with rfl|rfl <;> simp
      have hu : {i} ∪ T ≠ ({i} : Finset α) := fun h => ht (h ▸ subset_union_right)
      have hne := not_or.mp (mt subset_singleton_iff.mpr ht)
      rw [if_neg hu]
      simp [hne.1,hne.2]
  have hu : S ∪ T ≠ {i} := fun h => hs (h ▸ subset_union_left)
  have hne := not_or.mp (mt subset_singleton_iff.mpr hs)
  simp [hu,hne.1,hne.2]

theorem singleton_sum (a c : α → ℂ) (i : α) (z : ℂ) :
    (∑ S : Finset α, ∑ T : Finset α,
      term a c S T * (if S ∪ T = {i} then z else 0)) = linearTerm (a i) (c i) * z := by
  simp only [union_single,ite_and,mul_add,sum_add_distrib,mul_ite,mul_zero]
  simp [term,linearTerm]
  ring

theorem localFactor_small (hp : p.Prime) (hw : p ∣ W) (hb : Nat.Coprime b W)
    (h : α → ℤ) (a c : α → ℂ) : localFactor W b h p a c = 1 := by
  rw [← empty_sum a c]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro T _
  by_cases hs : S ∪ T = ∅
  · rw [if_pos hs,hs,density_empty hp,Complex.ofReal_one]
    rfl
  rw [if_neg hs,density_small hp hw hb h (nonempty_iff_ne_empty.mpr hs),Complex.ofReal_zero]
  rfl

theorem localFactor_good (hp : p.Prime) (hw : ¬p ∣ W) (b : ℕ)
    (hh : ¬collide p h) (a c : α → ℂ) :
    localFactor W b h p a c =
      1 + ∑ i, linearTerm (a i) (c i) * (p:ℂ)⁻¹ := by
  change (∑ S : Finset α, ∑ T : Finset α,
    term a c S T * (localDensity W b h p (S ∪ T) : ℂ)) = _
  simp only [density_good hp hw b hh,mul_add,sum_add_distrib,empty_sum,mul_sum]
  congr 1
  simp_rw [sum_comm (s := univ (α := Finset α)) (t := univ (α := α))]
  exact sum_congr rfl fun i _ => singleton_sum a c i _

omit [Fintype α] [DecidableEq α] in
theorem term_bound {a c : α → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1)
    (S T : Finset α) : ‖term a c S T‖ ≤ 1 := by
  rw [term,norm_mul,norm_prod,norm_prod]
  simp only [norm_neg]
  apply mul_le_one₀ (prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => ha _))
    (prod_nonneg (fun _ _ => norm_nonneg _))
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hc _)

theorem localFactor_bad (hp : p.Prime) (hw : ¬p ∣ W) (b : ℕ)
    (h : α → ℤ) {a c : α → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖localFactor W b h p a c - 1‖ ≤ 4^Fintype.card α * (p:ℝ)⁻¹ := by
  rw [← empty_sum a c]
  unfold localFactor
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _S : Finset α, ∑ _T : Finset α, (p:ℝ)⁻¹)
  · apply sum_le_sum
    intro S _
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro T _
    by_cases he : S ∪ T = ∅
    · rw [if_pos he,he,density_empty hp,Complex.ofReal_one,term,sub_self,norm_zero]
      positivity
    rw [if_neg he,mul_zero,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (density_nonneg _ _ _ _ _)]
    exact (mul_le_of_le_one_left (density_nonneg _ _ _ _ _) (term_bound ha hc _ _)).trans
      (density_le hp hw _ _ (nonempty_iff_ne_empty.mpr he))
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,Nat.cast_pow,
    Nat.cast_ofNat,← mul_assoc,← mul_pow]
  norm_num

end Progressions.Selberg

