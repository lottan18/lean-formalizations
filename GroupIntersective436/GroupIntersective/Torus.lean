import GroupIntersective.TerminalInterval

/-! Fourier inversion and Parseval on any interval of length one.
The sign convention agrees with the trigonometric polynomials in §2. -/
noncomputable section
open Real Polynomial Finset MeasureTheory GroupIntersective.Sieve
open scoped ComplexConjugate
namespace GroupIntersective

theorem e_zero : e 0 = 1 := by simp [e]

@[fun_prop]
theorem continuous_fourierSum (s : Finset ℤ) (f : ℤ → ℂ) : Continuous (fourierSum s f) := by
  have he := continuous_e
  unfold fourierSum
  fun_prop

theorem orthogonality (t : ℝ) (k : ℤ) :
    (∫ x in Set.Icc t (t+1), e (k*x)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk,e_zero,Real.volume_real_Icc]
  let c := (k:ℂ)*(2*Real.pi*Complex.I)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (by exact_mod_cast hk)
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
  have he (x : ℝ) : e (k*x) = Complex.exp (c*x) := by
    simp only [e,c,Complex.ofReal_mul,Complex.ofReal_intCast]
    ring_nf
  simp_rw [he]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : t ≤ t+1),
    integral_exp_mul_complex hc,Complex.ofReal_add,Complex.ofReal_one,mul_add,mul_one,
    Complex.exp_add,show Complex.exp c = 1 from Complex.exp_int_mul_two_pi_mul_I k,
    mul_one,sub_self,zero_div,if_neg hk]

theorem fourier_inversion (t : ℝ) {s : Finset ℤ} (f : ℤ → ℂ) {m : ℤ} (hm : m ∈ s) :
    (∫ x in Set.Icc t (t+1), e (m*x) * fourierSum s f x) = f m := by
  have he (x : ℝ) : e (m*x)*fourierSum s f x = ∑ n ∈ s, f n * e ((↑(m-n):ℝ)*x) := by
    rw [fourierSum,mul_sum]
    apply sum_congr rfl
    intro n _
    rw [Int.cast_sub,sub_eq_add_neg,add_mul,e_add]
    ring
  have hc := continuous_e
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => Continuous.integrableOn_Icc (by fun_prop))]
  simp_rw [integral_const_mul,orthogonality,sub_eq_zero]
  simp [mul_ite,hm]

theorem parseval (s : Finset ℤ) (f : ℤ → ℂ) (t : ℝ) :
    (∫ x in Set.Icc t (t+1), ‖fourierSum s f x‖^2) = ∑ n ∈ s, ‖f n‖^2 := by
  have he (x : ℝ) : (↑(‖fourierSum s f x‖^2):ℂ) =
      ∑ n ∈ s, conj (f n) * (e (n*x) * fourierSum s f x) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm]
    conv_lhs => lhs; rw [fourierSum,map_sum]
    rw [sum_mul]
    apply sum_congr rfl
    intro n _
    rw [map_mul,← e_neg,neg_mul,neg_neg,mul_assoc]
  have hc := continuous_e
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => Continuous.integrableOn_Icc (by fun_prop))]
  apply sum_congr rfl
  intro n hn
  rw [integral_const_mul,fourier_inversion t f hn,mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

def indicatorHat (A : Finset ℤ) := fourierSum A (fun _ => 1)
def balancedHat (A : Finset ℤ) (X : ℝ) := fourierSum (box X) (balanced A X)

theorem fourier_triple (A : Finset ℤ) (X t : ℝ) (hA : A ⊆ box X)
    (f g : ℤ → ℂ) :
    (∫ ξ in Set.Icc t (t+1), indicatorHat A ξ * fourierSum (box X) f (-ξ) *
      fourierSum (Icc (-⌊X⌋) ⌊X⌋) g ξ) =
      ∑ x ∈ A, ∑ y ∈ box X, f y * g (y-x) := by
  let S := Icc (-⌊X⌋) ⌊X⌋
  have he (ξ : ℝ) : indicatorHat A ξ * fourierSum (box X) f (-ξ) * fourierSum S g ξ =
      ∑ x ∈ A, ∑ y ∈ box X, f y * (e ((↑(y-x):ℝ)*ξ) * fourierSum S g ξ) := by
    unfold indicatorHat
    rw [fourierSum,sum_mul,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [fourierSum,mul_sum,sum_mul]
    apply sum_congr rfl
    intro y _
    rw [Int.cast_sub,sub_eq_add_neg,add_mul,e_add,neg_mul_neg]
    ring
  have hc := continuous_e
  change (∫ ξ in Set.Icc t (t+1), indicatorHat A ξ * fourierSum (box X) f (-ξ) *
    fourierSum S g ξ) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => Continuous.integrableOn_Icc (by fun_prop))]
  apply sum_congr rfl
  intro x hx
  rw [integral_finsetSum _ (fun _ _ => Continuous.integrableOn_Icc (by fun_prop))]
  apply sum_congr rfl
  intro y hy
  have hx' := mem_Icc.mp (hA hx)
  have hy' := mem_Icc.mp hy
  rw [integral_const_mul,fourier_inversion t g (show y-x ∈ S by rw [mem_Icc]; omega)]

end GroupIntersective
