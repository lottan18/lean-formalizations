import GroupIntersective.Central

/-! Equations (10.15) and (10.16), via the finite geometric series. -/
noncomputable section
open Real Finset
namespace GroupIntersective

theorem box_geometric {X : ℝ} (hx : 0 ≤ X) (ξ : ℝ) :
    indicatorHat (box X) ξ * (e ξ - 1) = 1 - e (-(⌊X⌋:ℝ)*ξ) := by
  simp only [indicatorHat,box,fourierSum,one_mul]
  have h : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr hx
  generalize ⌊X⌋ = n at *
  induction n using Int.induction_on with
  | zero => simp [e_zero]
  | pred n _ => omega
  | succ n ih =>
    have he : Icc 1 ((n:ℤ)+1) = insert ((n:ℤ)+1) (Icc 1 (n:ℤ)) := by
      ext m; simp only [mem_insert,mem_Icc]; omega
    rw [he,sum_insert (by simp),add_mul,ih (by omega),mul_sub,mul_one,← e_add,
      show -(((n:ℤ)+1:ℤ):ℝ)*ξ+ξ = -((n:ℤ):ℝ)*ξ by push_cast; ring]
    ring

theorem box_sine {t ξ : ℝ} (ht : 0 ≤ t) (hl : t ≤ ξ) (hu : ξ ≤ 1-t) :
    4*t ≤ ‖e ξ - 1‖ := by
  have hlower {x : ℝ} (hx : t ≤ x) (hx' : x ≤ 1/2) : 2*t ≤ sin (π*x) := by
    have h := mul_le_sin (mul_nonneg pi_pos.le (ht.trans hx))
      (by linarith [mul_le_mul_of_nonneg_left hx' pi_pos.le])
    rw [show 2 / π * (π*x) = 2*x by field_simp] at h
    linarith
  have h : 2*t ≤ sin (π*ξ) := by
    by_cases hξ : ξ ≤ 1/2
    · exact hlower hl hξ
    · rw [← sin_pi_sub,show π-π*ξ = π*(1-ξ) by ring]
      exact hlower (by linarith) (by linarith)
  rw [e,show (ξ:ℂ)*(2*(π:ℂ)*Complex.I) = Complex.I * ((2*π*ξ:ℝ):ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2*π*ξ/2 = π*ξ by ring]
  exact le_trans (by linarith) (le_abs_self _)

theorem equation_10_15 {A : Finset ℤ} {X : ℝ} (hx : 0 < X)
    (hA : A ⊆ box X) (ξ : ℝ) :
    ‖balancedHat A X (-ξ) - indicatorHat A (-ξ)‖ =
      density A X * ‖indicatorHat (box X) ξ‖ := by
  have hα : 0 ≤ density A X := by unfold density; positivity
  rw [balancedHat_eq _ hA,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hα,indicatorHat_neg,Complex.norm_conj]

theorem equation_10_16 {A : Finset ℤ} {X D τ : ℝ}
    (hx : 0 < X) (hA : A ⊆ box X) (hn : Narrow D τ) {ξ : ℝ} (hξ : ξ ∈ away D τ) :
    ‖balancedHat A X (-ξ) - indicatorHat A (-ξ)‖ ≤ density A X * D := by
  obtain ⟨⟨q,a⟩,hp,hp'⟩ := Set.mem_iUnion₂.mp hξ
  obtain ⟨hq,hD,_⟩ := mem_fractions.mp hp
  obtain ⟨_,_,hl,hu⟩ := hn.bounds hp hp'
  have hb := box_sine (by positivity) hl hu
  rw [equation_10_15 hx hA]
  apply mul_le_mul_of_nonneg_left _ (by unfold density; positivity)
  apply le_trans _ hD
  have hq0 : 0 < (q:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ (show 0 < 4*(1/(2*(q:ℝ))) by positivity)
  apply (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
  rw [← norm_mul,box_geometric hx.le]
  apply (norm_sub_le _ _).trans
  rw [norm_one,e_norm]
  exact le_of_eq (by field_simp; ring)

end GroupIntersective
