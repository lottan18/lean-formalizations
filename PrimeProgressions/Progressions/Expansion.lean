import Progressions.AxisAverage
open Finset PrimeLattice.IndependentBases PrimeLattice.BoxDuals
open PrimeLattice.CoherentDensification
noncomputable section
namespace Progressions.Forms
variable {U T G : Type*} [Fintype U] [Fintype T] [AddCommGroup G] [Fintype G]

def subproduct (s : T → U → G) (nu : G → ℝ) (S : Finset U) :=
  average (fun t => average (fun x => ∏ u ∈ S, nu (x+s t u)))

def Uniform (s : T → U → G) (nu : G → ℝ) (η : ℝ) :=
  ∀ S : Finset U, |subproduct s nu S - 1| ≤ η

variable [DecidableEq U]
def factor (c : ℝ) (S : Finset U) := ∏ _i ∈ univ \ S, c

theorem expand (s : T → U → G) (nu : G → ℝ) (c : ℝ) :
    cubeForm s (fun _ x => nu x + c) =
      ∑ S ∈ (univ : Finset U).powerset, factor c S * subproduct s nu S := by
  unfold cubeForm subproduct factor
  simp only [prod_add]
  simp_rw [average_finset_sum,average_mul_const]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem expand_constants (c : ℝ) :
    (∑ S ∈ (univ : Finset U).powerset, factor c S) = (1+c)^Fintype.card U := by
  have h := prod_add (fun _ => (1:ℝ)) (fun _ => c) (univ : Finset U)
  simpa only [prod_const_one,one_mul,prod_const,card_univ,factor] using h.symm

theorem error_bound {s : T → U → G} {nu : G → ℝ} {η : ℝ} (hu : Uniform s nu η)
    {c : ℝ} (hc : |c| = 1) :
    |cubeForm s (fun _ x => nu x + c) - (1+c)^Fintype.card U| ≤
      2^Fintype.card U * η := by
  rw [expand,← expand_constants,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _S ∈ (univ : Finset U).powerset, η := by
      apply sum_le_sum
      intro S _
      rw [← mul_sub_one,abs_mul]
      have he : |factor c S| = 1 := by simp [factor,hc]
      rw [he,one_mul]
      exact hu S
    _ = _ := by simp [nsmul_eq_mul]

theorem centered [Nonempty U] {s : T → U → G} {nu : G → ℝ} {η : ℝ}
    (hu : Uniform s nu η) :
    |cubeForm s (fun _ x => nu x - 1)| ≤ 2^Fintype.card U * η := by
  simpa only [sub_eq_add_neg,add_neg_cancel,zero_pow Fintype.card_ne_zero,neg_zero,add_zero]
    using error_bound hu (show |(-1:ℝ)|=1 by norm_num)

theorem plus {s : T → U → G} {nu : G → ℝ} {η : ℝ}
    (hu : Uniform s nu η) (hη : η ≤ 1) :
    cubeForm s (fun _ x => nu x + 1) ≤ 2^Fintype.card U * 2 := by
  have h := (abs_le.mp (error_bound hu (show |(1:ℝ)| = 1 from abs_one))).2
  norm_num at h
  linarith [mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 2^Fintype.card U) hη]

end Progressions.Forms
