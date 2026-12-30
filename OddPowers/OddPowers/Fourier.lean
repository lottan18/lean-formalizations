import OddPowers.Greedy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Fourier identities (1.4), (3.4) and (3.6)
Work with the real part of the expanded square. -/
noncomputable section
open MeasureTheory Real Finset
namespace OddPowers

def wave (m : ℤ) (α : ℝ) := cos (m * π * 2 * α)

def energy (A : Finset ℕ) (α : ℝ) := ∑ x ∈ A, ∑ y ∈ A, wave ((x:ℤ)-y) α

@[fun_prop] theorem wave_cont (m : ℤ) : Continuous (wave m) := by unfold wave; fun_prop
@[fun_prop] theorem energy_cont (A : Finset ℕ) : Continuous (energy A) := by unfold energy; fun_prop

theorem energy_nonneg (A : Finset ℕ) (α : ℝ) : 0 ≤ energy A α := by
  let t (x : ℕ) := (x:ℝ)*π*2*α
  have he (x y : ℕ) : wave ((x:ℤ)-y) α = cos (t x)*cos (t y) + sin (t x)*sin (t y) := by
    rw [← cos_sub,wave]
    unfold t
    push_cast
    ring_nf
  simp only [energy,he,sum_add_distrib,← mul_sum,← sum_mul,← sq]
  positivity

theorem wave_int (m : ℤ) :
    (∫ t in (0:ℝ)..1, wave m t) = if m=0 then 1 else 0 := by
  split_ifs with hm
  · simp [hm,wave]
  unfold wave
  rw [intervalIntegral.integral_comp_mul_left cos (by exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hm) pi_pos.ne') (by norm_num) : (m:ℝ)*π*2 ≠ 0),
    integral_cos,mul_one,mul_zero,show (m:ℝ)*π*2 = ((m*2:ℤ):ℝ)*π by push_cast; ring,
    sin_int_mul_pi,sin_zero,sub_zero,smul_zero]

theorem energy_int (A : Finset ℕ) : (∫ t in (0:ℝ)..1, energy A t) = A.card := by
  unfold energy
  rw [intervalIntegral.integral_finsetSum (by intros; apply Continuous.intervalIntegrable; fun_prop)]
  have he (x) (hx : x ∈ A) :
      (∫ t in (0:ℝ)..1, ∑ y ∈ A, wave ((x:ℤ)-y) t) = 1 := by
    rw [intervalIntegral.integral_finsetSum (by intros; apply Continuous.intervalIntegrable; fun_prop)]
    simp [wave_int,sub_eq_zero,hx]
  rw [sum_eq_card_nsmul he,nsmul_eq_mul,mul_one]

theorem energy_near {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N)
    {t : ℝ} (ht : 0 ≤ t) (hl : N*π*2*t ≤ 1) :
    (A.card:ℝ)^2/2 ≤ energy A t := by
  have hf (x) (hx : x ∈ A) (y) (hy : y ∈ A) : 1/2 ≤ wave ((x:ℤ)-y) t := by
    have h : |(((x:ℤ)-y:ℤ):ℝ)| ≤ N := by
      have h₁ := (mem_Icc.mp (hA hx)).2
      have h₂ := (mem_Icc.mp (hA hy)).2
      exact_mod_cast (show |(x:ℤ)-y| ≤ N by rw [abs_le]; omega)
    have hu : |(((x:ℤ)-y:ℤ):ℝ)*π*2*t| ≤ 1 := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_nonneg ht]
      exact le_trans (by gcongr) hl
    apply le_trans _ one_sub_sq_div_two_le_cos
    nlinarith [sq_abs ((((x:ℤ)-y:ℤ):ℝ)*π*2*t),abs_nonneg ((((x:ℤ)-y:ℤ):ℝ)*π*2*t)]
  apply le_trans _ (sum_le_sum (fun x hx => sum_le_sum (hf x hx)))
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem wave_ortho {m n : ℤ} (ha : m+n ≠ 0) (hb : m-n ≠ 0) :
    (∫ t in (0:ℝ)..1, wave m t * wave n t) = 0 := by
  have he (t : ℝ) : wave m t * wave n t = (wave (m+n) t + wave (m-n) t)/2 := by
    unfold wave
    push_cast
    rw [add_mul,add_mul,add_mul,sub_mul,sub_mul,sub_mul,cos_add,cos_sub]
    ring
  simp_rw [he,div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_add
    ((wave_cont _).intervalIntegrable ..) ((wave_cont _).intervalIntegrable ..),
    wave_int,wave_int,if_neg ha,if_neg hb,add_zero,zero_mul]

end OddPowers
