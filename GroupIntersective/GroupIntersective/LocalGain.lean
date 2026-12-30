import Mathlib.Analysis.Real.Pi.Bounds
import GroupIntersective.Blocks

/-! Local phase replacement for the proof of Lemma 5.4. The estimate
combines the norm and the signed sum, as in Green–Sawhney, Lemma 6.2. -/
noncomputable section
open Real Finset
namespace GroupIntersective

def signedMass (A : Finset ℤ) (X : ℝ) (S : Finset ℤ) :=
  ((S ∩ A).card:ℝ) - density A X*S.card

theorem balanced_sum (A S : Finset ℤ) (X : ℝ) :
    ∑ n ∈ S, balanced A X n = (signedMass A X S:ℂ) := by
  simp only [balanced,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,sum_const,
    nsmul_eq_mul,mul_one,signedMass,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_natCast,mul_comm]

theorem balanced_norm {A S : Finset ℤ} {X : ℝ} (hx : 0 < X) :
    ∑ n ∈ S, ‖balanced A X n‖ ≤ ((S ∩ A).card:ℝ) + density A X*S.card := by
  have ha : 0 ≤ density A X := by unfold density; positivity
  apply le_trans (sum_le_sum (fun n _ =>
    norm_sub_le (if n ∈ A then (1:ℂ) else 0) (density A X:ℂ)))
  simp only [apply_ite norm,norm_one,norm_zero,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ha,sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,
    nsmul_eq_mul,mul_one,mul_comm]
  exact le_rfl

theorem phase_near {a b η : ℝ} (hh : 8*|a-b| ≤ η) :
    ‖e a-e b‖ ≤ η := by
  have h : e a = e (a-b)*e b := by rw [← e_add,sub_add_cancel]
  rw [h,← sub_one_mul,norm_mul,e_norm,mul_one,e,
    show ((a-b:ℝ):ℂ)*(2*(π:ℂ)*Complex.I) =
      Complex.I*((2*π*(a-b):ℝ):ℂ) by push_cast;ring]
  apply le_trans Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)).trans hh

def quiet (A : Finset ℤ) (X ξ η : ℝ) (S : Finset ℤ) : Prop :=
  ‖fourierSum S (balanced A X) ξ‖ + signedMass A X S ≤
    (31/160)*η*density A X*S.card

theorem quiet_small {A S : Finset ℤ} {X ξ η r : ℝ}
    (hx : 0 < X) (hη : 0 < η) (hη' : η < 1)
    (hm : ((S ∩ A).card:ℝ) ≤ (1+η/20)*density A X*S.card)
    (hr : ∀ n ∈ S, 8*|-(n:ℝ)*ξ-r| ≤ η/32) :
    quiet A X ξ η S := by
  let α := density A X
  let f := balanced A X
  have ha : 0 ≤ α := by unfold α density; positivity
  have hb : ((S ∩ A).card:ℝ) ≤ 2*α*S.card :=
    hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) ha) (by positivity))
  have herr : ‖fourierSum S f ξ - (signedMass A X S:ℂ) * e r‖ ≤
      (3*α*S.card)*(η/32) := by
    rw [fourierSum,← balanced_sum,Finset.sum_mul,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans (b:=(∑ n ∈ S, ‖f n‖)*(η/32))
    · rw [Finset.sum_mul]
      apply sum_le_sum
      intro n hn
      change ‖f n * _ - f n * _‖ ≤ _
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left (phase_near (hr n hn)) (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (balanced_norm hx).trans
    unfold α at hb ⊢
    linarith
  have ht := norm_le_norm_sub_add (fourierSum S f ξ) ((signedMass A X S:ℂ) * e r)
  rw [norm_mul,e_norm,mul_one,Complex.norm_real,Real.norm_eq_abs] at ht
  have hs : |signedMass A X S| + signedMass A X S ≤ η/10 * α * S.card := by
    by_cases hp : 0 ≤ signedMass A X S
    · rw [abs_of_nonneg hp]
      unfold signedMass α; linarith
    · rw [abs_of_neg (lt_of_not_ge hp),neg_add_cancel]; positivity
  unfold quiet
  change ‖fourierSum S f ξ‖ + _ ≤ _ * α * _
  linarith only [hs,ht,herr]

end GroupIntersective
