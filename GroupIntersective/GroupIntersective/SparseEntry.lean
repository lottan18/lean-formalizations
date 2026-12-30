import GroupIntersective.ClassicalCase

/-! The opening of §12. Apply Lemma 10.1 with ε/6, preserving the
original modulus window and absorbing the interval alternative with j=1. -/
noncomputable section
open Real Polynomial Filter Finset
namespace GroupIntersective

theorem sparse_window {ε : ℝ} (he : 0 < ε) {X : ℝ} (hx : 1 ≤ log X) :
    F ε X ≤ F (ε/6) X ∧ weylCutoff ε X ≤ weylCutoff (ε/6) X := by
  have h : exponent ε ≤ exponent (ε/6) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  refine ⟨Real.rpow_le_rpow_of_exponent_le hx h,exp_le_exp.mpr ?_⟩
  rw [modulusExponent_eq he,modulusExponent_eq (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hx (add_le_add le_rfl h)

def FourierInput (A : Finset ℤ) (X ε C b : ℝ) : Prop :=
  let α := density A X
  ∃ ξ : ℝ, |ξ| ≤ arcRadius C α X ∧
    b*α^2*X^2 ≤ frequencyMass (ε/6) (arcCount (ε/6) C α) A ξ

theorem equation_12_2 {h : ℤ[X]} (hi : IsIntersective h) (hm : Lemma_10_1 hi)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C b : ℝ, 1 ≤ C ∧ 0 < b ∧ ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (A : Finset ℤ) (c : ℝ),
      0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X → A ⊆ box X → Avoids (auxiliary hi ℓ) ↑A →
      c < 1/10 → exp (-c*F ε X) < density A X → density A X ≤ c →
      FourierInput A X ε C b ∨ IntervalGain A X b := by
  obtain ⟨F₀,hf,hm'⟩ := hm
  have he' : 0 < ε/6 := by positivity
  obtain ⟨C,b,hC,hb,hfm⟩ := hm' (ε/6) he'
  refine ⟨C,b,hC,hb,?_⟩
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,F_large he,
    threshold_exp (by linarith : 0 < F₀) he' h.natDegree,hfm] with X hx hF hthr hf'
  intro ℓ A c hℓ hle hA hfree hc hl hu
  obtain ⟨h₁,h₂⟩ := sparse_window he hx
  apply hf' ℓ A hℓ (hle.trans h₂) hA hfree (by linarith)
  exact hthr.trans ((exp_le_exp.mpr (by nlinarith [hF.1])).trans hl.le)

def SparseGain {h : ℤ[X]} (hi : IsIntersective h) (ε D d X : ℝ) (A : Finset ℤ) : Prop :=
  let α := density A X
  ∃ (q n : ℕ) (x : ℤ), 0 < q ∧ 0 < n ∧ Progression X x (scale hi q) n ∧
    ∃ j : ℕ, 1 ≤ j ∧ (j:ℝ) ≤ 2 * loss α ∧
    X * exp (-D * (loss α)^(1+ε) * j) ≤ n ∧
    α * (1 + d)^j ≤ density (pullback A x (scale hi q) n) n

theorem sparse_interval {h : ℤ[X]} (hi : IsIntersective h) {ε X D d b : ℝ}
    (he : 0 < ε) (hx : 0 < X) (hb : 0 < b) (hD : 2+|log b| ≤ D) (hd : d ≤ b)
    {A : Finset ℤ} (ha : 0 < density A X) (hu : density A X ≤ 1/10)
    (hg : IntervalGain A X b) : SparseGain hi ε D d X A := by
  let α := density A X
  let L := loss α
  have hl : 1 ≤ L := (le_log_iff_exp_le (by positivity)).mpr
    ((le_div_iff₀ ha).mpr (by nlinarith [Real.exp_one_lt_d9]))
  have hl0 : 0 < L := by linarith
  have hD0 : 0 < D := by linarith [abs_nonneg (log b)]
  have hpow : L ≤ L^(1+ε) := Real.self_le_rpow_of_one_le hl (by linarith)
  have hsmall : exp (-D*L^(1+ε)) ≤ b/L^2 := by
    rw [← le_log_iff_exp_le (by positivity),log_div hb.ne' (by positivity),log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos hl0,neg_le_abs (log b),
      mul_le_mul_of_nonneg_left hpow hD0.le,
      mul_le_mul_of_nonneg_right hD hl0.le,
      le_mul_of_one_le_right (abs_nonneg (log b)) hl]
  obtain ⟨x,n,hn,hP,hsize,hgain⟩ := hg
  refine ⟨1,n,x,one_pos,hn,by rwa [scale_one],1,le_rfl,?_,?_,?_⟩
  · rw [Nat.cast_one]
    change 1 ≤ 2*L
    linarith
  · rw [Nat.cast_one,mul_one]
    exact (mul_le_mul_of_nonneg_left hsmall hx.le).trans
      ((show X*(b/L^2) = b*X/L^2 by ring).le.trans hsize)
  · rw [scale_one,pow_one,mul_comm]
    exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hd) ha.le).trans hgain

end GroupIntersective
