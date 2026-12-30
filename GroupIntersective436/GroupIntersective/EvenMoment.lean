import GroupIntersective.Fourier

/-! A finite even-moment version of the hypercontractivity estimate used
in the Green–Sawhney level inequality. We prove the special case by
iterating a one-coordinate estimate with a quadratic and a high-moment
term. This supplies the product-space input directly. -/
noncomputable section
open Real Finset
namespace GroupIntersective.GS

private theorem remainder (k : ℕ) {x t R : ℝ} (hx : 0 ≤ x) (hu : x ≤ R)
    (ht : |x+t| ≤ R) :
    |(x+t)^(k+2) - (x^(k+2) + (k+2:ℝ)*x^(k+1)*t)| ≤
      (k+2:ℝ)^2 * R^k * t^2 := by
  induction k with
  | zero =>
    norm_num
    rw [show (x+t)^2 - (x^2+2*x*t) = t^2 by ring, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg t]
  | succ k ih =>
    have hR := hx.trans hu
    push_cast
    rw [show (x+t)^(k+1+2) - (x^(k+1+2) + (k+1+2:ℝ)*x^(k+1+1)*t) =
      (x+t)*((x+t)^(k+2) - (x^(k+2)+(k+2:ℝ)*x^(k+1)*t)) +
      (k+2:ℝ)*x^(k+1)*t^2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (k+2:ℝ)*x^(k+1)*t^2 by positivity)]
    refine (add_le_add (mul_le_mul ht ih (abs_nonneg _) hR)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx hu (k+1)) (by positivity : 0 ≤ (k+2:ℝ))) (sq_nonneg t))).trans ?_
    rw [show R*((k+2:ℝ)^2*R^k*t^2) + (k+2:ℝ)*R^(k+1)*t^2 =
      ((k+2:ℝ)^2+(k+2))*R^(k+1)*t^2 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by nlinarith [(Nat.cast_nonneg (α := ℝ) k)]) (by positivity)) (sq_nonneg _)

private theorem taylor (k : ℕ) {x t y : ℝ} (hx : 0 ≤ x) (ht : |t| = y) :
    (x+t)^(k+2) ≤ x^(k+2) + (k+2:ℝ)*x^(k+1)*t +
      3*(k+2:ℝ)^2*x^k*y^2 + (8*(k+2:ℝ)*y)^(k+2) := by
  have hy : 0 ≤ y := ht ▸ abs_nonneg _
  let p : ℝ := k+2
  have hp : 0 < p := by unfold p; positivity
  have hb : |x+t| ≤ x+y := (abs_add_le x t).trans (by rw [abs_of_nonneg hx,ht])
  have h := (le_abs_self _).trans (remainder k hx (le_add_of_nonneg_right hy) hb)
  rw [← sq_abs t,ht] at h
  suffices u : p^2 * (x+y)^k * y^2 ≤ 3*p^2*x^k*y^2 + (8*p*y)^(k+2) by
    unfold p at u
    linarith
  by_cases hsmall : p*y ≤ x
  · have aux : (x+y)^k ≤ 3*x^k := by
      have h₁ : x+y ≤ exp (1/p) * x := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp (1/p)) hx)
        rw [add_mul,one_mul,one_div,inv_mul_eq_div]
        linarith [(le_div_iff₀ hp).mpr (by linarith : y*p ≤ x)]
      refine (pow_le_pow_left₀ (by positivity) h₁ k).trans ?_
      rw [mul_pow,← exp_nat_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine le_trans (exp_le_exp.mpr ?_) (exp_one_lt_d9.le.trans (by norm_num))
      rw [mul_one_div, div_le_iff₀ hp]
      unfold p
      linarith
    apply le_add_of_le_of_nonneg _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux (sq_nonneg p))
      (sq_nonneg y)]
  · apply le_add_of_nonneg_of_le (by positivity)
    have hu : x+y ≤ 8*p*y := by
      have : 2*y ≤ p*y := mul_le_mul_of_nonneg_right (by unfold p; simp) hy
      linarith
    rw [pow_add]
    have : p*y ≤ 8*p*y := by nlinarith
    calc
      _ = (x+y)^k * (p*y)^2 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hu _)
        (pow_le_pow_left₀ (by positivity) this _) (by positivity) (by positivity)


private theorem endpoints {x y z : ℝ} (h : |z| ≤ x*y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ a*(x*y)+b*(-x*y)=z := by
  have hp := (abs_nonneg z).trans h
  rcases hp.eq_or_lt with he|hlt
  · exact ⟨1,0,by norm_num,by norm_num,by norm_num, by linarith [abs_le.mp h]⟩
  obtain ⟨hl,hu⟩ := abs_le.mp h
  refine ⟨(x*y+z)/(2*(x*y)),(x*y-z)/(2*(x*y)),div_nonneg (by linarith) (by positivity),
    div_nonneg (by linarith) (by positivity),?_,?_⟩
  · rw [← add_div,div_eq_iff (by positivity : (2:ℝ)*(x*y) ≠ 0)]
    ring
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
      div_eq_iff (by positivity : (2:ℝ)*(x*y) ≠ 0)]
    ring

private theorem moment_pair (n : ℕ) {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hz : |Z| ≤ √X*√Y) :
    (X+Y+2*Z)^(n+1) ≤ X^(n+1) + (2*(n+1:ℝ)*X^n)*Z +
      12*(n+1:ℝ)^2*X^n*Y + (16*(n+1:ℝ))^(2*(n+1))*Y^(n+1) := by
  obtain ⟨a,b,ha,hb,hab,hz⟩ := endpoints hz
  let x := √X
  let y := √Y
  have hxx : x^2=X := sq_sqrt hx
  have hyy : y^2=Y := sq_sqrt hy
  have hxy : X+Y+2*Z = a*(x+y)^2+b*(x+ -y)^2 := by
    change a*(x*y)+b*(-x*y)=Z at hz
    rw [← hz,← hxx,← hyy]
    linear_combination -(x^2+y^2)*hab
  have hc := (convexOn_pow (n+1)).2 (show (x+y)^2 ∈ Set.Ici (0:ℝ) from sq_nonneg (x+y))
    (show (x+ -y)^2 ∈ Set.Ici (0:ℝ) from sq_nonneg (x+ -y)) ha hb hab
  simp only [smul_eq_mul,← pow_mul,mul_add,mul_one] at hc
  have ht := taylor (2*n) (sqrt_nonneg X) (abs_of_nonneg (sqrt_nonneg Y))
  have hu := taylor (2*n) (sqrt_nonneg X) (show |-y| = y by rw [abs_neg,abs_of_nonneg (sqrt_nonneg Y)])
  rw [hxy]
  refine (hc.trans (add_le_add (mul_le_mul_of_nonneg_left ht ha)
    (mul_le_mul_of_nonneg_left hu hb))).trans ?_
  have he₁ : x^(2*n) = X^n := by rw [pow_mul,hxx]
  have he₂ : x^(2*n+2) = X^(n+1) := by rw [pow_add,he₁,hxx,pow_succ]
  have he₃ : (8*((2:ℝ)*n+2)*y)^(2*n+2) = (16*(n+1:ℝ))^(2*(n+1))*Y^(n+1) := by
    rw [show 8*((2:ℝ)*n+2) = 16*(n+1:ℝ) by ring, mul_pow,show 2*n+2=2*(n+1) by omega,
      pow_mul y,hyy]
  push_cast
  rw [he₃,he₂,pow_succ x (2*n),he₁,hyy]
  change a*(x*y)+b*(-x*y)=Z at hz
  rw [← hz]
  linear_combination (X^(n+1)+12*(n+1:ℝ)^2*X^n*Y+(16*(n+1:ℝ))^(2*(n+1))*Y^(n+1))*hab

private theorem quadratic (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^(n+1) + 12*(n+1:ℝ)^2*x^n*y ≤ (x+16*(n+1:ℝ)*y)^(n+1) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    cases n with
    | zero => norm_num; linarith
    | succ n => simp; positivity
  have u := one_add_mul_le_pow (show -2 ≤ 16*(n+1:ℝ)*y/x by
    linarith [show 0 ≤ 16*(n+1:ℝ)*y/x by positivity]) (n+1)
  have hmul := mul_le_mul_of_nonneg_right u (pow_nonneg hx (n+1))
  rw [← mul_pow,add_mul (1:ℝ) _ x,one_mul,div_mul_cancel₀ _ h.ne'] at hmul
  refine le_trans ?_ hmul
  push_cast
  rw [pow_succ]
  field_simp
  nlinarith


open scoped ComplexConjugate

variable {ι : Type} {I : Finset ι} {w : ι → ℝ}

private theorem vector_CS (hw : ∀ i ∈ I, 0 ≤ w i) (a b : ι → ℂ) :
    |∑ i ∈ I, w i*(a i*conj (b i)).re| ≤
      √(∑ i ∈ I, w i*‖a i‖^2) * √(∑ i ∈ I, w i*‖b i‖^2) := by
  let u (c : ι → ℂ) (i : ι) := √(w i) * ‖c i‖
  have hu (c : ι → ℂ) : ∑ i ∈ I, (u c i)^2 = ∑ i ∈ I, w i*‖c i‖^2 :=
    sum_congr rfl fun i hi => by unfold u; rw [mul_pow,sq_sqrt (hw i hi)]
  rw [← hu,← hu,← sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _),← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq I (u a) (u b))
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hh := Complex.abs_re_le_norm (a i*conj (b i))
  rw [Complex.norm_mul,Complex.norm_conj] at hh
  rw [abs_mul,abs_of_nonneg (hw i hi)]
  unfold u
  convert mul_le_mul_of_nonneg_left hh (hw i hi) using 1
  rw [mul_mul_mul_comm, ← sq,sq_sqrt (hw i hi)]

private theorem vector_bound (hw : ∀ i ∈ I, 0 ≤ w i) (n : ℕ) (a b : ι → ℂ) :
    let X := ∑ i ∈ I, w i * ‖a i‖^2
    let Y := ∑ i ∈ I, w i * ‖b i‖^2
    let Z := ∑ i ∈ I, w i * (a i*conj (b i)).re
    (∑ i ∈ I, w i * ‖a i+b i‖^2)^(n+1) ≤ X^(n+1) + (2*(n+1:ℝ)*X^n)*Z +
      12*(n+1:ℝ)^2*X^n*Y + (16*(n+1:ℝ))^(2*(n+1))*Y^(n+1) := by
  intro X Y Z
  have hx : 0 ≤ X := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hy : 0 ≤ Y := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have he : ∑ i ∈ I, w i * ‖a i+b i‖^2 = X+Y+2*Z := by
    unfold X Y Z
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_add]
    ring
  rw [he]
  exact moment_pair n hx hy (vector_CS hw a b)


theorem coordinate (hw : ∀ i ∈ I, 0 ≤ w i) {m q : ℕ} (hm : 1 ≤ m) (hq : 0 < q)
    (a : ι → ℂ) (b : ℕ → ι → ℂ) (hb : ∀ i ∈ I, ∑ r ∈ range q, b r i = 0) :
    let X := ∑ i ∈ I, w i * ‖a i‖^2
    let Y := fun r => ∑ i ∈ I, w i * ‖b r i‖^2
    (∑ r ∈ range q, (∑ i ∈ I, w i * ‖a i+b r i‖^2)^m) / q ≤
      (X + 16*(m:ℝ)*((∑ r ∈ range q, Y r)/q))^m +
        (16*(m:ℝ))^(2*m)*((∑ r ∈ range q, (Y r)^m)/q) := by
  cases m with
  | zero => omega
  | succ n =>
    intro X Y
    let Z := fun r => ∑ i ∈ I, w i * (a i*conj (b r i)).re
    have hx : 0 ≤ X := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
    have hy : 0 ≤ (∑ r ∈ range q, Y r) / (q:ℝ) :=
      div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun i hi =>
        mul_nonneg (hw i hi) (sq_nonneg _)) (by positivity)
    have hz : ∑ r ∈ range q, Z r = 0 := by
      unfold Z
      rw [sum_comm]
      refine sum_eq_zero fun i hi => ?_
      rw [←mul_sum,←Complex.re_sum,←mul_sum,←map_sum,hb i hi]
      simp
    have h := div_le_div_of_nonneg_right
      (sum_le_sum (s := range q) fun r _ => vector_bound hw n a (b r))
      (by positivity : 0 ≤ (q:ℝ))
    refine h.trans ?_
    push_cast
    change (∑ r ∈ range q, (X^(n+1) + (2*(n+1:ℝ)*X^n)*Z r +
      12*(n+1:ℝ)^2*X^n*Y r + (16*(n+1:ℝ))^(2*(n+1))*(Y r)^(n+1))) / (q:ℝ) ≤ _
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
      ←mul_sum,hz,mul_zero,add_zero,sum_const,card_range,nsmul_eq_mul]
    refine le_trans ?_ (add_le_add (quadratic n hx hy) (le_refl _))
    field_simp
    exact le_rfl

end GroupIntersective.GS
