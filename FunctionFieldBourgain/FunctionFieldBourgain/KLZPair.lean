import FunctionFieldBourgain.KLZAxis

/-! # Removing the unused second coordinate in the cited theorem -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset
open scoped Classical
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {p : ℕ}
  [Fact p.Prime] {r : ι → ℕ} {s t : ℕ}

theorem tuples_card (F : Type*) [Field F] [Fintype F] (s t : ℕ) :
    (tuples F s t).card = (Fintype.card F)^(s*t) := by
  rw [tuples,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,card_ball,
    ← pow_mul,Nat.mul_comm]

omit [Fact p.Prime] [Fintype F] in
theorem axis_equations (u w x y : Fin s → F[X]) :
    (∀ j ∈ axisSystem p r, powerPair j u y = powerPair j w x) ↔
      ∀ j ∈ shadow p r, powerSum j u = powerSum j w := by
  constructor
  · intro h j hj
    simpa only [powerPair,powerSum,pow_zero,mul_one] using
      h (j,0) ((axis_mem _ _).mpr ⟨Or.inr hj,rfl⟩)
  · rintro h ⟨a,b⟩ hab
    obtain ⟨ha,rfl⟩ := (axis_mem a b).mp hab
    rcases ha with rfl|ha
    · simp [powerPair]
    · simpa only [powerPair,powerSum,pow_zero,mul_one] using h a ha

omit [Fact p.Prime] in
theorem pairCount_axis (F : Type*) [Field F] [Fintype F] (p : ℕ) (r : ι → ℕ) (s t : ℕ) :
    pairCount F (axisSystem p r) s t = J F p r s t * (Fintype.card F:ℝ)^(2*s*t) := by
  rw [pairCount,J,sum_mul]
  apply sum_congr rfl
  intro w _
  rw [sum_mul]
  apply sum_congr rfl
  intro u _
  simp only [axis_equations,sum_const,nsmul_eq_mul,tuples_card,Nat.cast_pow,
    show 2*s*t = s*t+s*t by ring,pow_add]
  ring

theorem mean_of_pair (H : KLZ F p) (hφ : 2 ≤ (independent p r).sup id)
    (hs : order p r ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 0 < t →
      J F p r s t ≤ C * (Fintype.card F:ℝ)^(((2*s:ℕ) - (weight p r:ℝ) + ε)*t) := by
  have he : ((independent p r).image axis).sup total = (independent p r).sup id := by
    rw [sup_image]
    rfl
  have hκ : ∑ j ∈ (independent p r).image axis, total j = weight p r := by
    rw [sum_image axis_inj.injOn]
    rfl
  obtain ⟨C,hC,h⟩ := H _ _ (axis_closed p r) (axis_independent p r) (hφ.trans he.ge) s
    (by rw [he,card_image_of_injective _ axis_inj]; exact hs) ε hε
  refine ⟨C,hC,?_⟩
  intro t ht
  have h' := h t ht
  rw [pairCount_axis,hκ] at h'
  have hq : 0 < (Fintype.card F:ℝ) := by positivity
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (Fintype.card F:ℝ)^(2*s*t))).mp
  refine h'.trans_eq ?_
  rw [mul_assoc,← Real.rpow_natCast (Fintype.card F:ℝ) (2*s*t),← Real.rpow_add hq]
  congr 2
  push_cast
  ring

end FunctionFieldBourgain.LLWProof
