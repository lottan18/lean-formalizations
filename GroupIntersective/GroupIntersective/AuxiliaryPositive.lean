import GroupIntersective.Positive

/-! Derivatives of the translated and rescaled polynomial, equation (4.4). -/
noncomputable section
open Polynomial
namespace GroupIntersective

theorem equation_4_4 {h : ℤ[X]} (hi : IsIntersective h) (hs : PositiveShape h)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {t : ℝ} (ht : 1 ≤ t) :
    0 < aeval t (auxiliary hi ℓ) ∧ 0 < aeval t (auxiliary hi ℓ).derivative ∧
      0 < aeval t (auxiliary hi ℓ).derivative.derivative := by
  have hl : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hr : -(ℓ:ℝ) < residue hi ℓ := by exact_mod_cast (residue_bounds hi hℓ).1
  have harg : 0 < (residue hi ℓ:ℝ) + ℓ*t := by nlinarith
  obtain ⟨h0,h1,h2⟩ := hs _ harg
  have hpos : 0 < (scale hi ℓ : ℝ) := by exact_mod_cast scale_pos hi ℓ
  have he := auxiliary_spec hi hℓ
  have ha := congrArg (aeval t) he
  have hb := congrArg (fun f => aeval t (derivative f)) he
  have hc := congrArg (fun f => aeval t (derivative (derivative f))) he
  simp only [shifted,derivative_comp,derivative_C_mul,derivative_C,
    zero_add,derivative_X,mul_one,aeval_comp,map_mul,map_add,aeval_C,aeval_X,algebraMap_int_eq,
    Int.coe_castRingHom,Int.cast_natCast] at ha hb hc
  refine ⟨pos_of_mul_pos_right (ha ▸ h0) hpos.le,?_,?_⟩
  · apply pos_of_mul_pos_right _ hpos.le
    rw [← hb]
    exact mul_pos hl h1
  · apply pos_of_mul_pos_right _ hpos.le
    rw [← hc]
    exact mul_pos hl (mul_pos hl h2)

end GroupIntersective
