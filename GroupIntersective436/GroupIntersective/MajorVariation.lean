import GroupIntersective.MajorAbel

/-! Derivative of the smooth factor and equation (9.4). -/
noncomputable section
open Real Polynomial Finset MeasureTheory GroupIntersective.Sieve
namespace GroupIntersective

def smoothFactor (w : ℝ → ℝ) (f : ℤ[X]) (X θ x : ℝ) : ℂ :=
  (w (evalR f x / X):ℂ) * e (-θ * evalR f x)

def smoothPrime (w : ℝ → ℝ) (f : ℤ[X]) (X θ x : ℝ) : ℂ :=
  ((deriv w (evalR f x / X) * (evalR f.derivative x / X):ℝ):ℂ) * e (-θ * evalR f x) +
  (w (evalR f x / X):ℂ) * (e (-θ * evalR f x) *
    (((-θ * evalR f.derivative x:ℝ):ℂ) * (2 * Real.pi * Complex.I)))

variable {w : ℝ → ℝ} (hw : SmoothWeight w)
include hw
theorem continuous_smoothFactor (f : ℤ[X]) (X θ : ℝ) : Continuous (smoothFactor w f X θ) :=
  (Complex.continuous_ofReal.comp (hw.smooth.continuous.comp
    ((continuous_evalR f).div_const X))).mul
    (continuous_e.comp (continuous_const.mul (continuous_evalR f)))

theorem continuous_smoothPrime (f : ℤ[X]) (X θ : ℝ) : Continuous (smoothPrime w f X θ) := by
  have hc := continuous_evalR f
  have hc' := continuous_evalR f.derivative
  have he := continuous_e
  have hdc := hw.smooth.continuous_deriv (by simp)
  have hw' := hw.smooth.continuous
  have hphase := he.comp ((continuous_const (y := -θ)).mul hc)
  have hphase' := (Complex.continuous_ofReal.comp
    ((continuous_const (y := -θ)).mul hc')).mul
    (continuous_const (y := 2 * Real.pi * Complex.I))
  exact ((Complex.continuous_ofReal.comp
    ((hdc.comp (hc.div_const X)).mul (hc'.div_const X))).mul hphase).add
    ((Complex.continuous_ofReal.comp (hw'.comp (hc.div_const X))).mul
      (hphase.mul hphase'))

theorem hasDerivAt_smoothFactor (f : ℤ[X]) (X θ x : ℝ) :
    HasDerivAt (smoothFactor w f X θ) (smoothPrime w f X θ x) x := by
  have hw' := (hw.smooth.differentiable (by simp) (evalR f x / X)).hasDerivAt
  have hf : HasDerivAt (evalR f) (evalR f.derivative x) x := f.hasDerivAt_aeval x
  exact (hw'.comp x (hf.div_const X)).ofReal_comp.mul
    (((hf.const_mul (-θ)).ofReal_comp.mul_const (2 * Real.pi * Complex.I)).cexp)

theorem smoothFactor_le (f : ℤ[X]) (X θ x : ℝ) : ‖smoothFactor w f X θ x‖ ≤ 1 := by
  rw [smoothFactor,norm_mul,e_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hw.range _).1]
  exact (hw.range _).2

theorem smoothPrime_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℤ[X]) (X θ x R : ℝ), 0 < X → 1 + |θ| *X ≤ R →
      0 < evalR f x → evalR f x ≤ X → 0 < evalR f.derivative x →
      ‖smoothPrime w f X θ x‖ ≤ K*R/X * evalR f.derivative x := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (hw.smooth.continuous_deriv (by simp)).continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨C+2*Real.pi,by positivity,?_⟩
  intro f X θ x R hx hR hf hb hd
  have h1 : 1 ≤ R := (le_add_of_nonneg_right (by positivity)).trans hR
  have hu := hC (evalR f x / X) ⟨by positivity,(div_le_one hx).mpr hb⟩
  have hv : |θ| ≤ R/X := (le_div_iff₀ hx).mpr (by linarith)
  unfold smoothPrime
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,e_norm,mul_one,Complex.norm_I,Complex.norm_ofNat,
    Real.norm_eq_abs,abs_of_nonneg (hw.range _).1,abs_of_pos Real.pi_pos,one_mul,
    abs_neg,abs_of_pos hd,norm_div,abs_of_pos hx]
  rw [Real.norm_eq_abs] at hu
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (hu.trans (le_mul_of_one_le_right hc h1)) (by positivity))
    (mul_le_mul (hw.range _).2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hv hd.le) (by positivity)) (by positivity) zero_le_one))
  exact le_of_eq (by ring)

theorem equation_9_4 {h : ℤ[X]} (hi : IsIntersective h) (hs : PositiveShape h) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ℓ : ℕ) (X Y R H v θ : ℝ), 0 < ℓ → 2 ≤ Y → 0 < H →
      R*H = Y-1 → 1 + |θ| *X ≤ R → 1 ≤ v → v+H ≤ Y →
      let f := auxiliary hi ℓ
      evalR f Y = X →
      ‖smoothFactor w f X θ (v+H)‖ + (∫ x in Set.Icc v (v+H), ‖smoothPrime w f X θ x‖) ≤ K := by
  obtain ⟨C,hC,hbound⟩ := smoothPrime_le hw
  refine ⟨1 + C*(4*(h.natDegree:ℝ)^2),by positivity,?_⟩
  intro ℓ X Y R H v θ hℓ hY hH hRH hR hv hvY f he
  have hx : 0 < X := he ▸ (equation_4_4 hi hs hℓ (t:=Y) (by linarith)).1
  have hy : 0 < Y := by linarith
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hp (x : ℝ) (hx : 1 ≤ x) := equation_4_4 hi hs hℓ hx
  have ht : evalR f (v+H)-evalR f v ≤ H * evalR f.derivative Y := by
    rw [← derivative_integral f (show v ≤ v+H by linarith)]
    apply le_trans (b := ∫ _ in Set.Icc v (v+H), evalR f.derivative Y)
    · apply setIntegral_mono_on (continuous_evalR _).integrableOn_Icc
        continuous_const.integrableOn_Icc measurableSet_Icc
      exact fun x h => (equation_8_11 hi hs hℓ hY (x:=x)
        ⟨hv.trans h.1,h.2.trans hvY⟩).1
    · rw [setIntegral_const,volume_real_Icc,add_sub_cancel_left,max_eq_left hH.le,smul_eq_mul]
  apply add_le_add (smoothFactor_le hw _ _ _ _)
  apply le_trans (b := ∫ x in Set.Icc v (v+H), C*R/X * evalR f.derivative x)
  · apply setIntegral_mono_on (continuous_smoothPrime hw _ _ _).norm.integrableOn_Icc
      (continuous_const.mul (continuous_evalR _)).integrableOn_Icc measurableSet_Icc
    intro x hxx
    have h1 := hv.trans hxx.1
    exact hbound f X θ x R hx hR (hp x h1).1
      ((evalR_mono (hxx.2.trans hvY) (fun y hy => (hp y (h1.trans hy.1)).2.1.le)).trans_eq he)
      (hp x h1).2.1
  rw [integral_const_mul,derivative_integral f (by linarith : v ≤ v+H)]
  have hb : evalR f.derivative Y ≤ 4*(h.natDegree:ℝ)^2 * (X/Y) := by
    rw [← he]
    exact (equation_8_11 hi hs hℓ hY (x:=Y) ⟨by linarith,le_rfl⟩).2
  apply (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hb hH.le))
    (by positivity : 0 ≤ C*R/X)).trans
  calc
    _ = C*(4*(h.natDegree:ℝ)^2)*(R*H/Y) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hy).mpr (by linarith))

end GroupIntersective
