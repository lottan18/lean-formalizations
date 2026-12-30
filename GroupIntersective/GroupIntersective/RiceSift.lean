import GroupIntersective.RiceClasses
import GroupIntersective.SieveDirect

/-! # Sieving a polynomial phase

Apply the paper's fundamental lemma to the three nonnegative weights
1, 1 + Re e(θf(n)) and 1 + Im e(θf(n)). Their main terms agree. The
error terms reduce to (A.3) and ordinary Weyl sums with a linear twist.
-/
noncomputable section
namespace GroupIntersective.Rice
open Finset Polynomial Real GroupIntersective.Sieve
open scoped Classical
variable {f : ℤ[X]} {N θ L U D : ℝ}

theorem joint_card (hd : 2 ≤ f.natDegree) (hN : 0 < N) (d : ℕ) :
    |(((Icc 1 ⌊N⌋).filter (joint (E f U 1 0) d)).card:ℝ) -
      N * primeMass (g f U 1) d| ≤ modulus f d := by
  have h := equation_A_3 (sieve_one hd U).1 0 d hN.le
  have he : spanI 0 N = Icc 1 ⌊N⌋ := by
    ext n
    simp only [spanI,mem_Ioc,Int.floor_zero,mem_Icc]
    omega
  rw [he,sub_zero] at h
  exact h.trans (Nat.cast_le.mpr (prod_le_prod' fun _ hp =>
    (j_lt hd (Nat.prime_of_mem_primeFactors hp)).le))

theorem projected (hN : 0 < N) (hd : 2 ≤ f.natDegree)
    (h : Twists f N θ L) (hL : 1 ≤ L)
    (χ : ℂ →+ ℝ) (hχ : ∀ z, |χ z| ≤ ‖z‖) (d : ℕ) :
    |(∑ n ∈ Icc 1 ⌊N⌋ with joint (E f U 1 0) d n, (1 + χ (wave f θ n))) -
      N * primeMass (g f U 1) d| ≤ 2 * (modulus f d:ℝ) * L := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← map_sum,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add (joint_card hd hN d)
    ((hχ _).trans (joint_twists (sieve_one hd U).1 h (by linarith) d))).trans
  nlinarith [show (0:ℝ) ≤ modulus f d by positivity]

theorem projected_sum (hN : 0 < N) (hd : 2 ≤ f.natDegree)
    (h : Twists f N θ L) (hL : 1 ≤ L) (hD : 1 ≤ D)
    {B : ℕ} (hm : ∀ d, Squarefree d → modulus f d ≤ B*d)
    (χ : ℂ →+ ℝ) (hχ : ∀ z, |χ z| ≤ ‖z‖) :
    ∑ d ∈ squarefreeUpTo D,
      |(∑ n ∈ Icc 1 ⌊N⌋ with joint (E f U 1 0) d n, (1 + χ (wave f θ n))) -
        N * primeMass (g f U 1) d| ≤ 2 * B * D^2 * L := by
  have hD' : 0 ≤ D := by linarith
  have hL' : 0 ≤ L := by linarith
  apply (sum_le_sum (g:=fun _ => 2 * ((B:ℝ)*D) * L) (fun d hd' => ?_)).trans
  · have hcard : ((squarefreeUpTo D).card:ℝ) ≤ D := by
      apply le_trans _ (Nat.floor_le hD')
      apply Nat.cast_le.mpr
      exact (card_filter_le _ _).trans (by simp)
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  obtain ⟨hd₁,hsq⟩ := mem_filter.mp hd'
  have hd₂ := (Nat.le_floor_iff hD').mp (mem_Icc.mp hd₁).2
  have hmd : (modulus f d:ℝ) ≤ B * D :=
    (show (modulus f d:ℝ) ≤ (B:ℝ)*d by exact_mod_cast hm _ hsq).trans
      (mul_le_mul_of_nonneg_left hd₂ (by positivity))
  exact (projected hN hd h hL χ hχ d).trans (by gcongr)

end GroupIntersective.Rice
