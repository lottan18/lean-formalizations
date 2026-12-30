import FunctionFieldBourgain.ECExpansion

/-! The one-step mean value recurrence. Split off the rank-sized
tuple, then apply the power-mean inequality to the remaining variables
before counting the solutions for each common residue. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset LLWProof Filter
open scoped Classical
variable {F ι I : Type*} [Field F] [Fintype F] [Fintype ι] [Fintype I] {p k n m s : ℕ}
    {r : ι → ℕ} {w z : F[X]}


lemma singular_norm (v : Cells F p r n) (w : F[X]) :
    ‖largeSum v‖^(rankSize p r) ≤ (singular p r n w).card + ‖regSum w v‖ := by
  have he := pow_wave v (ball F n) id (Keys p r)
  simp only [id_eq,Function.id_comp] at he
  have hs : (largeSum v)^rankSize p r =
      (∑ x ∈ singular p r n w, pairing v (sums p r x)) + regSum w v := by
    rw [largeSum,rankSize,he,regSum,regular,singular,heads,sum_filter_add_sum_filter_not]
  rw [← norm_pow,hs]
  apply (norm_add_le _ _).trans
  apply add_le_add_left
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) fun x _ => ?_).trans_eq ?_)
  · simp only [pairing,norm_prod,char,AddChar.norm_apply,prod_const_one,le_refl]
  · rw [sum_const,nsmul_eq_mul,mul_one]

lemma split_pointwise (v : Cells F p r n) (w : F[X]) (s : ℕ) :
    ‖largeSum v‖^(2*(rankSize p r+s)) ≤
      2 * (((singular p r n w).card:ℝ)^2 * ‖largeSum v‖^(2*s) +
       ‖regSum w v‖^2 * ‖largeSum v‖^(2*s)) := by
  rw [mul_add 2,pow_add,Nat.mul_comm 2 (rankSize p r),pow_mul,← add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (pow_le_pow_left₀ (by positivity) (singular_norm v w) 2).trans
    (by nlinarith [sq_nonneg (((singular p r n w).card:ℝ)-‖regSum w v‖)])

lemma power_mean {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℂ) (l : ℕ) :
    S.card * ‖∑ x ∈ S, f x‖^l ≤ ((S.card:ℝ)^l) * ∑ x ∈ S, ‖f x‖^l := by
  have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  have h := holder_one S hS f (x:=‖∑ x ∈ S, f x‖/(S.card:ℝ)) (by positivity)
    (by rw [mul_div_cancel₀ _ hc.ne']) l
  rw [div_pow,← mul_div_assoc] at h
  exact ((div_le_iff₀ (by positivity)).mp h).trans_eq (mul_comm _ _)

lemma sum_means {α β : Type*} [Fintype β] (S : Finset α) (hS : S.Nonempty)
    (f : β → α → ℂ) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) (l : ℕ) {C : ℝ}
    (h : ∀ a ∈ S, (∑ b, g b * ‖f b a‖^l) ≤ C) :
    (∑ b, g b * ‖∑ a ∈ S, f b a‖^l) ≤ ((S.card:ℝ)^l) * C := by
  have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  apply (mul_le_mul_iff_of_pos_left hc).mp
  rw [mul_sum,mul_left_comm (S.card:ℝ) _ C]
  calc
    _ ≤ ∑ b, (S.card:ℝ)^l * ∑ a ∈ S, g b * ‖f b a‖^l := by
      apply sum_le_sum
      intro b _
      rw [← mul_sum,mul_left_comm,mul_left_comm ((S.card:ℝ)^l)]
      exact mul_le_mul_of_nonneg_left (power_mean S hS (f b) l) (hg b)
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul])

variable [Fact p.Prime] [CharP F p]

def lifts (F : Type*) [Fintype F] (p : ℕ) (r : ι → ℕ) (m : ℕ) :=
  ((∏ i : Keys p r, i.val : ℕ) : ℝ) * ((Fintype.card F:ℝ)^m)^
    (rankSize p r * height p r - weight p r)

theorem recurrence (hw : Irreducible w) (hm : w.Monic) (hn : w.natDegree ≤ n)
    (hk : 0 < height p r) (hN : n ≤ height p r*w.natDegree) (s : ℕ) :
    J F p r (rankSize p r + s) n ≤ 2 * (
      ((singular p r n w).card:ℝ)^2 * J F p r s n +
      ((Fintype.card F:ℝ)^w.natDegree)^(2*s) * ((Fintype.card F:ℝ)^(rankSize p r*n) *
        (lifts F p r w.natDegree * J F p r s (n-w.natDegree)))) := by
  have hreg := sum_means (ball F w.natDegree) (ball_nonempty _ _)
    (fun v : Cells F p r n => fun z => resSum w z v) (fun v => ‖regSum w v‖^2)
    (fun _ => by positivity) (2*s) (fun z hz => regular_moment hw hm hn hk hN hz s)
  have he (v : Cells F p r n) : (∑ z ∈ ball F w.natDegree, resSum w z v) = largeSum v :=
    (foliate hm hn (wave v)).symm
  simp only [he,card_ball,Nat.cast_pow] at hreg
  have hq : 0 < (Fintype.card F:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_of_pos_left (show 0 < cellMass F p r n by unfold cellMass; positivity)).mp
  rw [← full_moment]
  apply (sum_le_sum (s:=univ) (fun v _ => split_pointwise v w s)).trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,full_moment]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hreg) (by norm_num : (0:ℝ) ≤ 2))
  unfold lifts
  exact le_of_eq (by ring)
end FunctionFieldBourgain.EC
