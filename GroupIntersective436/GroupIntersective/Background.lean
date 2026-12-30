import GroupIntersective.CommonModulus

/-! Removing the zero character and the contribution of [X] in (12.10). -/
noncomputable section
open Real Finset
namespace GroupIntersective.Sparse

variable {Q a : ℕ} {X ξ η : ℝ} {A : Finset ℤ}

theorem nonzero_box (hx : 0 < X) (ha : a ∈ (range Q).erase 0)
    (hξ : |ξ| ≤ 1/(2*(Q:ℝ))) :
    ‖indicatorHat (box X) (a/(Q:ℝ)+ξ)‖ ≤ (Q:ℝ) := by
  obtain ⟨ha,hQ⟩ := mem_erase.mp ha
  have hlt := mem_range.mp hQ
  have hq : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hl : 1/(2*(Q:ℝ)) ≤ a/(Q:ℝ)+ξ := by
    have h : 1/(Q:ℝ) ≤ a/(Q:ℝ) := by
      gcongr
      exact_mod_cast (show 1 ≤ a by omega)
    linarith [(abs_le.mp hξ).1,show 1/(Q:ℝ) = 2*(1/(2*(Q:ℝ))) by ring]
  have hu : a/(Q:ℝ)+ξ ≤ 1-1/(2*(Q:ℝ)) := by
    have h : (a:ℝ)+1 ≤ Q := by exact_mod_cast Nat.succ_le_of_lt hlt
    have h' : a/(Q:ℝ)+1/Q ≤ 1 := by rw [← add_div,div_le_one hq]; exact h
    linarith [(abs_le.mp hξ).2,show 1/(Q:ℝ) = 2*(1/(2*(Q:ℝ))) by ring]
  have hb := box_sine (by positivity) hl hu
  apply le_of_mul_le_mul_right _ (show 0 < 4*(1/(2*(Q:ℝ))) by positivity)
  apply (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
  rw [← norm_mul,box_geometric hx.le]
  apply (norm_sub_le _ _).trans
  rw [norm_one,e_norm]
  exact le_of_eq (by field_simp; ring)

theorem nonzero_balanced (hx : 0 < X) (hA : A ⊆ box X) (ha : a ∈ (range Q).erase 0)
    (hξ : |ξ| ≤ 1/(2*(Q:ℝ))) :
    ‖indicatorHat A (a/(Q:ℝ)+ξ)‖^2/2 ≤
      ‖balancedHat A X (a/(Q:ℝ)+ξ)‖^2 + (density A X*Q)^2 := by
  let θ := a/(Q:ℝ)+ξ
  have hα : 0 ≤ density A X := by unfold density; positivity
  have he : ‖indicatorHat A θ‖ ≤ ‖balancedHat A X θ‖ + density A X*Q := by
    calc
      _ = ‖balancedHat A X θ + (density A X:ℂ) * indicatorHat (box X) θ‖ := by
        rw [balancedHat_eq A hA,sub_add_cancel]
      _ ≤ _ := by
        apply (norm_add_le _ _).trans
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hα]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (nonzero_box hx ha hξ) hα)
  have h := pow_le_pow_left₀ (norm_nonneg _) he 2
  change ‖indicatorHat A θ‖^2/2 ≤ ‖balancedHat A X θ‖^2 + (density A X*Q)^2
  nlinarith [sq_nonneg (‖balancedHat A X θ‖-density A X*Q)]

theorem remove_background (hx : 0 < X) (hA : A ⊆ box X)
    (hξ : |ξ| ≤ 1/(2*(Q:ℝ))) :
    (∑ a ∈ (range Q).erase 0, ‖indicatorHat A (a/(Q:ℝ)+ξ)‖^2)/2 ≤
      (∑ a ∈ range Q, ‖balancedHat A X (a/(Q:ℝ)+ξ)‖^2) + (density A X)^2*Q^3 := by
  rw [sum_div]
  apply (sum_le_sum (fun a ha => nonzero_balanced hx hA ha hξ)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _))
  have hcard : ((range Q).erase 0).card ≤ Q := (card_le_card (erase_subset _ _)).trans
    (card_range _).le
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)).trans
  exact le_of_eq (by ring)

theorem final_mass (hx : 0 < X) (hA : A ⊆ box X)
    (hξ : |ξ| ≤ 1/(2*(Q:ℝ))) (hsize : (Q:ℝ)^3 ≤ η*X^2)
    (hm : 4*η*(density A X)^2*X^2 ≤
      ∑ a ∈ (range Q).erase 0, ‖indicatorHat A (a/(Q:ℝ)+ξ)‖^2) :
    η*(density A X)^2*X^2 ≤ ∑ a ∈ range Q, ‖balancedHat A X (a/(Q:ℝ)+ξ)‖^2 := by
  linarith [remove_background hx hA hξ,mul_le_mul_of_nonneg_left hsize (sq_nonneg (density A X))]

end GroupIntersective.Sparse
