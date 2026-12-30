import Progressions.PSZMixRelCond

open Filter Finset Polynomial MeasureTheory
open scoped Topology RealInnerProductSpace Classical
noncomputable section
namespace Progressions.PSZ.Mix.Rel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ) {D : ℕ}


variable [IsProbabilityMeasure μ]



variable {κ : Type*} [Fintype κ] (A : Set Ω) (Q : κ → R[X])

def ind (E : Set Ω) := E.indicator (fun _ => (1:ℝ))

def event (n : ℕ) (j : κ) := T.move ((Q j).eval (n:R)) ⁻¹' A

omit [IsProbabilityMeasure μ] in
lemma good_ind (hA : MeasurableSet A) : Good μ (ind A) := by
  refine ⟨measurable_const.indicator hA,1,le_rfl,Eventually.of_forall fun x => ?_⟩
  by_cases h : x ∈ A <;> simp [ind,h]

omit [IsProbabilityMeasure μ] [Fintype κ] in
lemma act_ind (n : ℕ) (j : κ) :
    T.act ((Q j).eval (n:R)) (ind A) = ind (event T A Q n j) := by
  ext x
  simp [event,ind,Set.indicator,Set.mem_preimage]

omit [IsProbabilityMeasure μ] in
lemma family_event (hQ : Function.Injective Q) (n : ℕ) :
    family T (univ.image Q) (fun _ => ind A) n = ind (⋂ j, event T A Q n j) := by
  unfold family
  rw [prod_image hQ.injOn]
  simp_rw [act_ind]
  ext x
  simp [prod_apply,ind,Set.indicator,prod_boole]

lemma family_proj_event (hA : MeasurableSet A) (hQ : Function.Injective Q) (n : ℕ) :
    family T (univ.image Q) (T.proj ∘ (fun _ => ind A)) n =ᵐ[μ]
      fun x => ∏ j, T.proj (ind (event T A Q n j)) x := by
  unfold family
  rw [prod_image hQ.injOn]
  have he : ∀ᵐ x ∂μ, ∀ j ∈ (univ : Finset κ),
      T.act ((Q j).eval (n:R)) (T.proj (ind A)) x = T.proj (ind (event T A Q n j)) x := by
    rw [eventually_all_finset]
    intro j _
    have h := proj_act T (good_ind A hA) ((Q j).eval (n:R))
    rw [act_ind] at h
    exact h
  filter_upwards [he] with x hx
  simp only [prod_apply,Function.comp_apply]
  exact prod_congr rfl hx

/-- Change the averaging interval from [0,N) to [1,N]. -/
lemma av_icc_zero {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun N => av N f) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / N) atTop (𝓝 0) := by
  have hl := (h.comp (tendsto_add_atTop_nat 1)).const_mul 2
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · exact Eventually.of_forall fun N =>
      div_nonneg (sum_nonneg (fun n _ => h0 n)) (by positivity)
  filter_upwards [eventually_ge_atTop 1] with N hN
  change _ ≤ 2 * av (N+1) f
  have hpos : 0 < (N:ℝ) := by exact_mod_cast hN
  have hle : (∑ n ∈ Icc 1 N, f n) ≤ ∑ n ∈ range (N+1), f n :=
    sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)) (fun i _ _ => h0 i)
  rw [av_real,← mul_div_assoc,div_le_div_iff₀ hpos (by positivity)]
  apply (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ ((N+1:ℕ):ℝ))).trans
  rw [mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun n _ => h0 n)
  have hs : (1:ℝ) ≤ N := by exact_mod_cast hN
  push_cast
  linarith

variable [IsAddTorsionFree R]

/-- Bergelson--Leibman, Corollary 2.9, in the form needed for the
primitive-extension argument. The polynomials may include zero. -/
theorem conditional_events (hT : WeakMix T) (hA : MeasurableSet A)
    (hQ : Function.Injective Q) (hz : ∀ j, (Q j).eval 0 = 0) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N,
      ∫ y, |T.proj (ind (⋂ j, event T A Q n j)) y -
        ∏ j, T.proj (ind (event T A Q n j)) y| ∂μ) / N) atTop (𝓝 0) := by
  have hs : ∀ p ∈ univ.image Q, p.eval 0 = 0 := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact hz j
  have h := conditional_pet T _ (fun _ => ind A) hT hs (fun _ => good_ind A hA)
  apply (av_icc_zero (fun _ => l1_nonneg) h).congr
  intro N
  congr 1
  apply sum_congr rfl
  intro n _
  rw [family_event T A Q hQ]
  apply integral_congr_ae
  filter_upwards [family_proj_event T A Q hA hQ n] with x hx
  simp only [Pi.sub_apply,hx]

end Progressions.PSZ.Mix.Rel
