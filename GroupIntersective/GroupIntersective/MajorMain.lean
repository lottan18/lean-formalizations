import GroupIntersective.MajorResidues

/-! Equation (9.7), with a separate bound for the n=1 contribution. -/
noncomputable section
open Real Polynomial Finset GroupIntersective.Sieve
namespace GroupIntersective

def majorMain (w : ℝ → ℝ) (f : ℤ[X]) (Q : ℕ) (A : ℤ) (U X θ : ℝ) : ℂ :=
  2 * (J f U:ℂ) * ((classMain w f Q U X θ * completeSum f U A Q).re:ℂ)

theorem sharp_fraction (f : ℤ[X]) (U : ℝ) (a : ℤ) (q : ℕ) :
    (((-a)*(correction f U q:ℤ):ℤ):ℝ) / (sharp f U q:ℝ) = -(a/(q:ℝ)) := by
  have hc : 0 < (correction f U q:ℝ) := by exact_mod_cast correction_pos _ _ _
  simp only [sharp,Int.cast_mul,Int.cast_natCast,Int.cast_neg,Nat.cast_mul]
  rw [mul_div_mul_right _ _ hc.ne',neg_div]

theorem double_real_bound {x y : ℂ} {J : ℝ} (hJ : 0 < J) :
    ‖2 * (J:ℂ) * (x.re:ℂ) - 2 * (J:ℂ) * (y.re:ℂ)‖ ≤ 2*J*‖x-y‖ := by
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hJ,Complex.norm_real,Real.norm_eq_abs,← Complex.sub_re]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)

theorem equation_9_7 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w) (hA : FundamentalLemma) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ℓ q R : ℕ) (X Y H U θ : ℝ) (a : ℤ), 0 < ℓ →
      0 < q → 2 ≤ Y → 0 < H → (R:ℝ)*H = Y-1 → 1+|θ| *X ≤ R → 3 ≤ U →
      let f := auxiliary hi ℓ
      let Q := sharp f U q
      let A := (-a)*(correction f U q:ℤ)
      sieveC * log U * log (log U) ≤ log (H/Q) →
      evalR f Y = X →
      ‖weightHat w f U X Y (a/(q:ℝ)+θ) - majorMain w f Q A U X θ‖ ≤
        K*J f U*(X*arcError U (H/Q)+(ℓ:ℝ)^(h.natDegree-1)) := by
  obtain ⟨K,hK,hbound⟩ := equation_9_6 hi hk hs hw hA
  let C := (h.natDegree:ℝ)^2*(coefficientConstant h:ℝ)
  have hc : 0 ≤ C := mul_nonneg (by positivity) (by exact_mod_cast coefficientConstant_nonneg h)
  refine ⟨2*(K+C),by positivity,?_⟩
  intro ℓ q R X Y H U θ a hℓ hq hY hH hRH hR hU f Q A hl he
  have hx : 0 < X := he ▸ (equation_4_4 hi hs hℓ (t:=Y) (by linarith)).1
  have hJ := J_pos (show 2 ≤ f.natDegree by unfold f; rwa [auxiliary_degree hi hℓ]) U
  have hQ : 0 < Q := sharp_pos hq
  have herr : 0 < arcError U (H/Q) := exp_pos _
  let L := (ℓ:ℝ)^(h.natDegree-1)
  let E := X*arcError U (H/Q)+L
  have hL : 0 < L := by unfold L; positivity
  have hE : 0 < E := by unfold E; positivity
  have hz := split_error hw f U X Y θ A hQ (by linarith) (mul_pos hK hE).le
    (M:=classMain w f Q U X θ) (fun b h => hbound ℓ Q R X Y H U θ b
      hℓ hQ hY hH hRH hR hU hl he (sharp_complete hq) h)
  have hb : |Dweight f 1| ≤ C*E := (auxiliary_derivative_one hi hk hℓ).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hc)
  have hu : -(a/(q:ℝ)+θ) = A/(Q:ℝ)-θ := by
    unfold A Q
    rw [sharp_fraction]
    ring
  rw [equation_8_9 hi hs hℓ he,hu,majorMain]
  apply (double_real_bound hJ).trans
  apply (mul_le_mul_of_nonneg_left
    (hz.trans (add_le_add_left hb (K*E))) (by positivity : 0 ≤ 2*J f U)).trans_eq
  change 2*J f U*(C*E+K*E) = 2*(K+C)*J f U*E
  ring

end GroupIntersective
