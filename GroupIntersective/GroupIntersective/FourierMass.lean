import GroupIntersective.Torus

/-! Equation (10.10). Avoidance kills the self-correlation. The mixed
correlation is the density times the positive contribution in (10.4). -/
noncomputable section
open Real Polynomial Finset MeasureTheory GroupIntersective.Sieve
open scoped ComplexConjugate Classical
namespace GroupIntersective

def trilinear (A : Finset ℤ) (X : ℝ) (g : ℝ → ℂ) (ξ : ℝ) :=
  indicatorHat A ξ * balancedHat A X (-ξ) * g ξ

@[fun_prop]
theorem continuous_indicatorHat (A : Finset ℤ) : Continuous (indicatorHat A) :=
  continuous_fourierSum _ _

@[fun_prop]
theorem continuous_balancedHat (A : Finset ℤ) (X : ℝ) : Continuous (balancedHat A X) :=
  continuous_fourierSum _ _

@[fun_prop]
theorem continuous_weightHat (w : ℝ → ℝ) (f : ℤ[X]) (U X Y : ℝ) :
    Continuous (weightHat w f U X Y) := continuous_fourierSum _ _

@[fun_prop]
theorem continuous_trilinear (A : Finset ℤ) (X : ℝ) {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous (trilinear A X g) := by unfold trilinear; fun_prop

theorem indicatorHat_neg (A : Finset ℤ) (ξ : ℝ) :
    indicatorHat A (-ξ) = conj (indicatorHat A ξ) := by
  simp [indicatorHat,fourierSum,← e_neg]

theorem balancedHat_eq (A : Finset ℤ) {X : ℝ} (hA : A ⊆ box X) (ξ : ℝ) :
    balancedHat A X ξ = indicatorHat A ξ - (density A X:ℂ)*indicatorHat (box X) ξ := by
  unfold balancedHat indicatorHat fourierSum balanced
  simp only [sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hA,mul_sum]

theorem balancedHat_neg (A : Finset ℤ) {X : ℝ} (hA : A ⊆ box X) (ξ : ℝ) :
    balancedHat A X (-ξ) = conj (balancedHat A X ξ) := by
  rw [balancedHat_eq _ hA,balancedHat_eq _ hA,indicatorHat_neg,indicatorHat_neg,map_sub,
    map_mul,Complex.conj_ofReal]

theorem energy_indicator (A : Finset ℤ) (t : ℝ) :
    (∫ ξ in Set.Icc t (t+1), ‖indicatorHat A ξ‖^2) = (A.card:ℝ) := by
  rw [indicatorHat,parseval]
  simp

theorem energy_balanced (A : Finset ℤ) {X : ℝ} (hx : 0 < X) (hA : A ⊆ box X) (t : ℝ) :
    (∫ ξ in Set.Icc t (t+1), ‖balancedHat A X (-ξ)‖^2) ≤ (A.card:ℝ) := by
  let α := density A X
  have he : α*X = A.card := div_mul_cancel₀ _ hx.ne'
  have hb (n : ℤ) : ‖balanced A X n‖^2 =
      (if n ∈ A then 1-2*α else 0) + α^2 := by
    unfold balanced
    by_cases hn : n ∈ A
    · rw [if_pos hn,if_pos hn,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,sq_abs]
      unfold α
      ring
    · rw [if_neg hn,if_neg hn,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs,zero_add]
  simp_rw [balancedHat_neg A hA,Complex.norm_conj]
  rw [balancedHat,parseval]
  simp_rw [hb]
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hA,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hc := mul_le_mul_of_nonneg_right (box_card_le hx.le) (sq_nonneg α)
  have h0 : 0 ≤ α := by unfold α density; positivity
  linarith [congrArg (fun x : ℝ => α*x) he,show 0 ≤ α*(A.card:ℝ) by positivity]

theorem avoidance_zero {h : ℤ[X]} (hi : IsIntersective h) (hs : PositiveShape h)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {A : Finset ℤ} (hfree : Avoids (auxiliary hi ℓ) ↑A)
    {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) (w : ℝ → ℝ) (U X Y : ℝ) :
    weight w (auxiliary hi ℓ) U X Y (x-y) = 0 := by
  let f := auxiliary hi ℓ
  unfold weight
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro n hn
  have hp : 0 < f.eval n := (signed_terms hi hs hℓ hn).1
  have hn0 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
  have he {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) : a-b ≠ f.eval n := by
    intro h
    have hab := hfree a ha b hb n.toNat (by omega)
      (by rw [Int.toNat_of_nonneg (by omega)]; exact h)
    omega
  rw [if_neg (he hx hy),if_neg (by have hh := he hy hx; unfold f at hh; omega),add_zero]

theorem equation_10_10 {h : ℤ[X]} (hi : IsIntersective h) (hs : PositiveShape h)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {A : Finset ℤ} {w : ℝ → ℝ} {U X Y : ℝ}
    (hx : 0 < X) (hA : A ⊆ box X) (hfree : Avoids (auxiliary hi ℓ) ↑A)
    (hlarge : density A X*X^2/256 < physical A X (weight w (auxiliary hi ℓ) U X Y)) (t : ℝ) :
    density A X^2*X^2/256 ≤
      ‖∫ ξ in Set.Icc t (t+1), trilinear A X (weightHat w (auxiliary hi ℓ) U X Y) ξ‖ := by
  let f := auxiliary hi ℓ
  let α := density A X
  let g := weight w f U X Y
  have he (x : ℤ) (hx : x ∈ A) (y : ℤ) :
      balanced A X y * (g (y-x):ℂ) = ((-α*g (x-y):ℝ):ℂ) := by
    have hg : g (y-x) = g (x-y) := by rw [← neg_sub x y]; exact weight_even _ _ _ _ _ _
    by_cases hy : y ∈ A
    · have hz : g (x-y) = 0 := avoidance_zero hi hs hℓ hfree hx hy _ _ _ _
      simp [hg,hz]
    · simp [hg,balanced,hy,α]
  have ht : (∫ ξ in Set.Icc t (t+1), trilinear A X (weightHat w f U X Y) ξ) =
      (↑(-α*physical A X g):ℂ) := by
    unfold trilinear balancedHat weightHat
    rw [fourier_triple A X t hA,physical,mul_sum,Complex.ofReal_sum]
    apply sum_congr rfl
    intro x h
    rw [mul_sum,Complex.ofReal_sum]
    exact sum_congr rfl fun y _ => he x h y
  rw [ht,Complex.norm_real,Real.norm_eq_abs,neg_mul,abs_neg]
  have hα : 0 ≤ α := by unfold α density; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hlarge.le hα).trans (le_abs_self _))
  unfold α
  exact le_of_eq (by ring)

end GroupIntersective
