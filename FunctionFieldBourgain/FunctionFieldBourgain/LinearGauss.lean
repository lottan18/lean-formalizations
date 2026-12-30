import FunctionFieldBourgain.Printed

/-! Separate supplement to the proof of Corollary C.4. The cited
Lemma 7.5 assumes k > 1. For k = 1 only, use complete-period
repetition to evaluate the very same normalized sum at scale 2m.
Then the same denominator contradiction applies. -/
noncomputable section
namespace FunctionFieldBourgain.Supplement
open Polynomial Finset Function MeasureTheory
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {p : ℕ}

theorem repeat_complete (r : ι → ℕ) {m : ℕ} {β : ι → Torus F} (h : Height β m) :
    weyl r (2*m) β = weyl r m β := by
  obtain ⟨⟨g,hg,rfl,hg'⟩,_⟩ := h
  rw [weyl,foliate hg (show g.natDegree ≤ 2*g.natDegree by omega)]
  simp only [phase_periodic hg' r,sum_const,nsmul_eq_mul,card_ball,Nat.cast_pow,
    show 2*g.natDegree-g.natDegree = g.natDegree by omega,← mul_sum,weyl,inv_pow]
  have hq : (Fintype.card F:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [two_mul,pow_add]
  field_simp

theorem gauss_linear (hc : CorollaryC2 F p) : GaussWithLinear F p := by
  intro κ _ r hi hr hp _
  apply GaussSumBound_of_scales (hc _ _ hi hr hp)
  intro m β hβ i
  by_cases h : r i = 1
  · exact ⟨2*m,by omega,by rw [h,one_mul],repeat_complete r hβ⟩
  · exact ⟨m,le_rfl,Nat.mul_le_mul_right _ (by have := hr i; omega),rfl⟩

theorem main_of_C2 [Fact p.Prime] [CharP F p] (P : ι → Polynomial F[X])
    (Ω : Type*) [MeasurableSpace Ω] (hc : CorollaryC2 F p) :
    MainTheorem P Ω := main_printed _ _ hc (gauss_linear hc)

end FunctionFieldBourgain.Supplement
