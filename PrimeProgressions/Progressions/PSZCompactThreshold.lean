import Progressions.PSZCompactEnergy

/-!
# From a bounded scalar observable to the compact factor

The boundary of a superlevel set may have positive mass. We estimate
only the strip strictly above the threshold. By restricting to a base cut,
its measure in every relevant fibre can be made uniformly small.
-/

noncomputable section
open MeasureTheory Filter
open scoped Classical symmDiff Topology
namespace Progressions.PSZ.Relative.Fibres
variable {R : Type} [CommRing R] {X Y : Type*} [m : MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : Action R μ} {S : Action R ν}
    {D : Fibres T S} {π : X → Y} {g : X → ℝ}

variable (D) in
def CompactFunction (g : X → ℝ) : Prop :=
  Measurable g ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᵐ y ∂ν, ∃ χ : R → Fin K,
    ∀ r s, χ r = χ s →
      let f x := |g (T.move r 0 x) - g (T.move s 0 x)|
      Integrable f (D.law y) ∧ (∫ x, f x ∂D.law y) ≤ ε

private theorem strip_small [IsFiniteMeasure μ] (hg : Measurable g) (t : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ μ.real (g ⁻¹' Set.Ioc t (t+d)) < ε := by
  let B (n : ℕ) := g ⁻¹' Set.Ioc t (t+1/(n+1:ℝ))
  have hmono : Antitone B := by
    intro i j hij x hx
    exact ⟨hx.1,hx.2.trans (add_le_add_right
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)) _)⟩
  have heq : (⋂ n, B n) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have hm := Set.mem_iInter.mp hx
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (show t < g x from (hm 0).1))
    have hh : g x ≤ t + 1 / (n + 1 : ℝ) := (hm n).2
    linarith
  have ht := tendsto_measure_iInter_atTop (μ:=μ) (s:=B)
    (fun i => (hg measurableSet_Ioc).nullMeasurableSet) hmono ⟨0,measure_ne_top _ _⟩
  rw [heq,measure_empty] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (ENNReal.ofReal_pos.mpr he)).exists
  exact ⟨1/(n+1:ℝ),by positivity,ENNReal.toReal_lt_of_lt_ofReal hn⟩

omit m in
private theorem strip_union (V : Set X) (a b : X → X) (g : X → ℝ) (t d : ℝ) :
    let A := (g ⁻¹' Set.Ioi t) ∩ V
    let B := (g ⁻¹' Set.Ioc t (t+d)) ∩ V
    (a ⁻¹' A) ∆ (b ⁻¹' A) ⊆
      ((a ⁻¹' V) ∆ (b ⁻¹' V)) ∪ (a ⁻¹' B) ∪ (b ⁻¹' B) ∪
        {x | d ≤ |g (a x) - g (b x)|} := by
  intro A B x
  simp only [A,B,Set.mem_symmDiff,Set.mem_inter_iff,Set.mem_union,Set.mem_preimage,
    Set.mem_Ioi,Set.mem_Ioc,Set.mem_ofPred_eq]
  rintro (⟨⟨ha,hv⟩,hn⟩|⟨⟨hb,hv⟩,hn⟩)
  · by_cases hw : b x ∈ V
    · have hb := le_of_not_gt fun h => hn ⟨h,hw⟩
      by_cases h : g (a x) ≤ t+d
      · exact .inl (.inl (.inr ⟨⟨ha,h⟩,hv⟩))
      exact .inr ((show d ≤ g (a x) - g (b x) by linarith).trans (le_abs_self _))
    exact .inl (.inl (.inl (.inl ⟨hv,hw⟩)))
  · by_cases hw : a x ∈ V
    · have ha := le_of_not_gt fun h => hn ⟨h,hw⟩
      by_cases h : g (b x) ≤ t+d
      · exact .inl (.inr ⟨⟨hb,h⟩,hv⟩)
      exact .inr ((show d ≤ -(g (a x) - g (b x)) by linarith).trans (neg_le_abs _))
    exact .inl (.inl (.inl (.inr ⟨hv,hw⟩)))


theorem Cuts.approx_threshold [Countable R] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hp : D.Cuts π) (hg : D.CompactFunction g) (t : ℝ) :
    D.Approximable (g ⁻¹' Set.Ioi t) := by
  refine ⟨hg.1 measurableSet_Ioi,fun δ hd ε he => ?_⟩
  let α := ε / 4
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨d,hd',h⟩ := strip_small (μ:=μ) hg.1 t (mul_pos hd ha)
  let B := g ⁻¹' Set.Ioc t (t+d)
  have hb : MeasurableSet B := hg.1 measurableSet_Ioc
  have hz (U : Set X) : ∅ ∆ U = U := by ext; simp [Set.mem_symmDiff]
  obtain ⟨V,hV,hv,hs⟩ := hp.localize (δ:=δ) hb MeasurableSet.empty ha (by rwa [hz])
  refine ⟨(g ⁻¹' Set.Ioi t) ∩ π ⁻¹' V,(hg.1 measurableSet_Ioi).inter (hp.meas hV),?_,?_⟩
  · have hsub : ((g ⁻¹' Set.Ioi t) ∩ π ⁻¹' V) ∆ (g ⁻¹' Set.Ioi t) ⊆ π ⁻¹' Vᶜ := by
      intro x
      simp only [Set.mem_symmDiff,Set.mem_inter_iff,Set.mem_preimage,Set.mem_compl_iff]
      tauto
    exact (measureReal_mono hsub).trans_lt ((hp.preimage hV.compl).trans_lt hv)
  have hs' : ∀ᵐ y ∂ν, (D.law y).real (B ∩ π ⁻¹' V) ≤ α := by simpa [hz] using hs
  have ht : ∀ᵐ y ∂ν, ∀ r, (D.law y).real (T.move r 0 ⁻¹' (B ∩ π ⁻¹' V)) ≤ α := by
    refine ae_all_iff.mpr fun r => ?_
    filter_upwards [D.equiv r 0 _ (hb.inter (hp.meas hV)),
      (S.inv r 0).quasiMeasurePreserving.ae hs'] with y hy hz
    exact hy.trans_le hz
  obtain ⟨K,hK⟩ := hp.small hV ha
  obtain ⟨L,hL⟩ := hg.2 _ (mul_pos hd' ha)
  let code := Fintype.equivFin (Fin K × Fin L)
  refine ⟨Fintype.card (Fin K × Fin L),?_⟩
  filter_upwards [ht,hK,hL] with y hy hk hl
  obtain ⟨f,hf⟩ := hk
  obtain ⟨q,hq⟩ := hl
  refine ⟨fun x => code (f x,q x),fun r s hrs => ?_⟩
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (code.injective hrs)
  obtain ⟨hi,hg'⟩ := hq _ _ h₂
  have hu := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun _ => abs_nonneg _)) hi d
  have hx := (mul_le_mul_iff_right₀ hd').mp (hu.trans hg')
  have hm := (measureReal_mono (μ:=D.law y)
    (strip_union (π ⁻¹' V) (T.move r 0) (T.move s 0) g t d)).trans (measureReal_union_le _ _)
  exact (hm.trans_lt (add_lt_add_of_lt_of_le
    ((measureReal_union_le _ _).trans_lt (add_lt_add_of_lt_of_le
      ((measureReal_union_le _ _).trans_lt (add_lt_add_of_lt_of_le (hf r s h₁) (hy r)))
      (hy s))) hx)).trans_eq (by unfold α; ring)

theorem Cuts.measurable [Countable R] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hp : D.Cuts π) (hg : D.CompactFunction g) : Measurable[D.factor] g :=
  measurable_of_Ioi fun t => D.measurable_factor.mpr (hp.approx_threshold hg t)

end Progressions.PSZ.Relative.Fibres

