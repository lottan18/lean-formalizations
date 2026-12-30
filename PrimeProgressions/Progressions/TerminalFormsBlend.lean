import Progressions.TerminalFormsRect

/-! Normalizing ν + 1 preserves the same subproduct accuracy. -/
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification PrimeLattice.BoxDuals
open scoped Classical
noncomputable section
namespace Progressions

variable {α T G : Type} [Fintype T] [Fintype G] [AddCommGroup G] {δ : ℝ}

theorem Forms.Uniform.blend {s : T → α → G} {ρ : G → ℝ}
    (h : Forms.Uniform s ρ δ) : Forms.Uniform s (fun x => (ρ x + 1)/2) δ := by
  intro S
  have he :
      Forms.subproduct s (fun x => (ρ x + 1)/2) S =
      (∑ A ∈ S.powerset, Forms.subproduct s ρ A) / 2^S.card := by
    unfold Forms.subproduct
    simp only [div_eq_mul_inv,prod_mul_distrib,prod_const,inv_pow,prod_add,one_pow,mul_one,
      average_mul_const,average_finset_sum]
  have hpos : 0 < (2:ℝ)^S.card := by positivity
  rw [he,div_sub_one hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  have hh : (∑ A ∈ S.powerset, (1:ℝ)) = 2^S.card := by simp
  conv_lhs => rw [← hh,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun A _ => h A)).trans (by
    simp [mul_comm]))

theorem Rect.Condition.blend {d N J K D V L U : ℕ} [NeZero N] {ρ : Box d N → ℝ}
    (h : Rect.Condition J K D V L U ρ δ) :
    Rect.Condition J K D V L U (fun x => (ρ x + 1)/2) δ := by
  intro α σ _ _ _ hj hk m hm q hq
  exact (h hj hk m hm q hq).blend

end Progressions
