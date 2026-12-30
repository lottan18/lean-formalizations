import OddPowers.ModernPhase

/-! The second moment over the highest free coefficient. On
expanding the square, geometric summation leaves a reciprocal
distance sum in the difference of the shifts. -/

noncomputable section
open Finset Real CircleMethod
namespace OddPowers.Modern
open VMVT
variable {P q d k s : ℕ} {a : ℤ} {α : ℝ}

def kernel (P : ℕ) (f g : ℕ → ℝ) (t : ℕ) : ℂ :=
  ∑ h ∈ Icc 1 P, stdExp (f h + t * g h)

theorem kernel_square (P t : ℕ) (f g : ℕ → ℝ) :
    ((‖kernel P f g t‖^2:ℝ):ℂ) =
      ∑ h ∈ Icc 1 P, ∑ j ∈ Icc 1 P,
        stdExp (f h - f j) * stdExp (t * (g h - g j)) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,kernel]
  simp only [map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro j _
  change stdExp _ * star (stdExp _) = _
  rw [star_stdExp,← stdExp_add,← stdExp_add]
  congr 1
  ring

theorem kernel_bound (P U : ℕ) (f g : ℕ → ℝ) :
    (∑ t ∈ Icc 1 U, ‖kernel P f g t‖^2) ≤
      ∑ h ∈ Icc 1 P, ∑ j ∈ Icc 1 P,
        expSumCap U (g h - g j) := by
  have hn : 0 ≤ ∑ t ∈ Icc 1 U, ‖kernel P f g t‖^2 := by positivity
  rw [← abs_of_nonneg hn,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum]
  simp_rw [kernel_square]
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro h _
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [← mul_sum,norm_mul,norm_stdExp,one_mul]
  exact geometric le_rfl le_rfl _

theorem profile_kernel (P r d : ℕ) (v : Fin d → ℕ) (t : ℕ) (α : ℝ) :
    shiftSum P r d α (v,t) = kernel P
      (fun h => h * ((r:ℝ)/P) + lower d α v h)
      (fun h => -(d+1:ℝ) * h * α) t := by
  unfold shiftSum twist kernel
  apply sum_congr rfl
  intro h _
  rw [← stdExp_add]
  simp [phase,add_assoc]

end OddPowers.Modern
end
