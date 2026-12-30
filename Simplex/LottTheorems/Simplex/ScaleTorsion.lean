import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Recovering a rational center from a simultaneous approximation -/

namespace LottTheorems.Simplex
noncomputable section

/-- Smallness of qβ in the quotient gives a rational center m/q and a real displacement
θ of size δ/q. The choice of the representative of qβ is the centered half-open period. -/
theorem exists_rational_center (q : ℕ) (hq : 0 < q) (β : UnitAddCircle) (δ : ℝ)
    (hβ : ‖q • β‖ ≤ δ) : ∃ m : ℕ, m < q ∧ ∃ θ : ℝ,
      |θ| ≤ δ/q ∧ β = (((m:ℝ)/q : ℝ) : UnitAddCircle) + (θ : UnitAddCircle) := by
  let y := AddCircle.equivIoc 1 (-(1/2:ℝ)) (q • β)
  have hy : ((y.val : ℝ) : UnitAddCircle) = q • β := AddCircle.coe_equivIoc
  have hym : |y.val| ≤ 1/2 := by
    obtain ⟨h1,h2⟩ := y.property
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hyabs : ‖q • β‖ = |y.val| := by
    rw [← hy]
    exact (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).2 (by simpa using hym)
  let θ := y.val/(q:ℝ)
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hθ : q • (θ : UnitAddCircle) = q • β := by
    rw [← hy, ← AddCircle.coe_nsmul]
    congr 1
    dsimp [θ]
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hqr.ne']
  have hz : q • (β-(θ : UnitAddCircle)) = 0 := by rw [nsmul_sub, hθ, sub_self]
  obtain ⟨m,hm,he⟩ := (AddCircle.nsmul_eq_zero_iff (p:=1) hq).1 hz
  refine ⟨m, hm, θ, ?_, ?_⟩
  · dsimp [θ]
    rw [abs_div, abs_of_pos hqr]
    exact div_le_div_of_nonneg_right (hyabs ▸ hβ) hqr.le
  · rw [mul_one] at he
    exact (eq_sub_iff_add_eq.mp he).symm

end
end LottTheorems.Simplex
