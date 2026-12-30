import FunctionFieldBourgain.KLZPair

/-! # The low-degree cases omitted by the hypothesis φ≥2
A nonempty reduced system with maximum 1 contains the linear sum.
The last variable on one side is therefore determined. -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset
open scoped Classical
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {p : ℕ}
  [Fact p.Prime] [CharP F p] {r : ι → ℕ} {s t j : ℕ}

omit [Fintype F] in
theorem linear_of_equations (h : 1 ∈ independent p r)
    {u w : Fin s → F[X]} (he : ∀ j ∈ shadow p r, powerSum j u = powerSum j w) :
    ∑ i, u i = ∑ i, w i := by
  obtain ⟨j,hj,h₁⟩ := mem_image.mp h
  have h' := he j hj
  rw [powerSum_strip p j u,powerSum_strip p j w,h₁,← iterateFrobenius_def,
    ← iterateFrobenius_def] at h'
  simpa only [powerSum,pow_one] using iterateFrobenius_inj F[X] p _ h'

theorem linear_card (h : 1 ∈ independent p r) (w : Fin (s+1) → F[X]) :
    ((tuples F (s+1) t).filter (fun u => ∀ j ∈ shadow p r, powerSum j u = powerSum j w)).card ≤
      (tuples F s t).card := by
  apply card_le_card_of_injOn (fun u (i : Fin s) => u i.succ)
  · exact fun _ hu => Fintype.mem_piFinset.mpr fun i =>
      Fintype.mem_piFinset.mp (mem_filter.mp hu).1 i.succ
  · intro u hu v hv he
    have ht := (linear_of_equations h (mem_filter.mp hu).2).trans
      (linear_of_equations h (mem_filter.mp hv).2).symm
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at ht
    have he' : ∀ i : Fin s, u i.succ = v i.succ := congrFun he
    simp_rw [he'] at ht
    exact funext (Fin.cases (add_right_cancel ht) he')

theorem J_linear (h : independent p r = {1}) (F : Type*) [Field F] [Fintype F] [CharP F p]
    (s t : ℕ) : J F p r (s+1) t ≤ (Fintype.card F:ℝ)^((s+1+s)*t) := by
  have hh : 1 ∈ independent p r := by simp [h]
  unfold J
  apply (sum_le_sum (g:=fun _ => ((tuples F s t).card:ℝ)) (fun w _ => ?_)).trans_eq ?_
  · rw [sum_const,nsmul_eq_mul,tuples_card,tuples_card,Nat.cast_pow,Nat.cast_pow,
      ← pow_add,← add_mul]
  · rw [sum_boole]
    exact Nat.cast_le.mpr (linear_card hh w)

omit [Fact p.Prime] [CharP F p] in
theorem J_trivial (F : Type*) [Field F] [Fintype F] (p : ℕ) (r : ι → ℕ) (s t : ℕ) :
    J F p r s t ≤ (Fintype.card F:ℝ)^(2*s*t) := by
  unfold J
  apply (sum_le_sum (g:=fun _ => ((tuples F s t).card:ℝ)) (fun w _ => ?_)).trans_eq ?_
  · rw [sum_const,nsmul_eq_mul,tuples_card,Nat.cast_pow,← pow_add]
    congr 1
    ring
  · rw [sum_boole]
    exact Nat.cast_le.mpr (card_filter_le _ _)

theorem J_small {ε : ℝ} (hε : 0 < ε) (hφ : (independent p r).sup id < 2)
    (hs : 0 < s) (t : ℕ) :
    J F p r s t ≤ (Fintype.card F:ℝ)^(((2*s:ℕ) - (weight p r:ℝ) + ε)*t) := by
  have hq : 1 ≤ (Fintype.card F:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=F)).le
  by_cases h : (independent p r).Nonempty
  · have h₁ : independent p r = {1} := by
      have he (a) (ha : a ∈ independent p r) : a = 1 := by
        have h₀ : a < 2 := lt_of_le_of_lt (le_sup (f:=id) ha) hφ
        have hh := independent_pos ha
        omega
      obtain ⟨j,hj⟩ := h
      exact eq_singleton_iff_unique_mem.mpr ⟨he j hj ▸ hj,he⟩
    cases s with
    | zero => omega
    | succ s =>
      apply (J_linear h₁ F s t).trans
      rw [← Real.rpow_natCast,weight,h₁,sum_singleton,Nat.cast_mul]
      apply Real.rpow_le_rpow_of_exponent_le hq
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast
      linarith
  · apply (J_trivial F p r s t).trans
    rw [← Real.rpow_natCast,weight,not_nonempty_iff_eq_empty.mp h,sum_empty,Nat.cast_mul]
    apply Real.rpow_le_rpow_of_exponent_le hq
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    push_cast
    linarith

/-- Lê–Liu–Wooley Theorem 2.5 from the two-variable statement of
Kuo–Liu–Zhao, including all degenerate systems. -/
theorem mean_of_KLZ (H : KLZ F p) : MeanValue F p := by
  intro κ _ r _ _ s hs ho ε hε
  rcases lt_or_ge ((independent p r).sup id) 2 with hφ|hφ
  · exact ⟨1,zero_lt_one,fun t _ => by rw [one_mul]; exact J_small hε hφ hs t⟩
  · exact mean_of_pair H hφ ho hε

theorem llw_of_KLZ (H : KLZ F p) : LLW F p := llw_of_mean_value (mean_of_KLZ H)

end FunctionFieldBourgain.LLWProof
