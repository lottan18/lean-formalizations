import GroupIntersective.Away

/-! Lemma 10.1, assuming the progression lemma, the sieve input, the
weight of Lemma 8.1, Rice's inverse theorem and Lemma 9.1. -/
noncomputable section
open Real Finset Polynomial Filter GroupIntersective.Sieve MeasureTheory
namespace GroupIntersective

theorem major_split {A : Finset ℤ} {X D τ : ℝ} (hn : Narrow D τ)
    {g : ℝ → ℂ} (hg : Continuous g)
    (hlarge : density A X^2*X^2/512 ≤ ‖∫ ξ in majorSet D τ, trilinear A X g ξ‖) :
    density A X^2*X^2/1024 ≤ ‖∫ ξ in Set.Icc (-τ) τ, trilinear A X g ξ‖ ∨
    density A X^2*X^2/1024 ≤ ‖∫ ξ in away D τ, trilinear A X g ξ‖ := by
  have hsub : away D τ ⊆ period τ := fun ξ hx => hn.subset (Or.inr hx)
  have hc := continuous_trilinear A X hg
  have hi : IntegrableOn (trilinear A X g) (period τ) := hc.integrableOn_Icc
  rw [majorSet,setIntegral_union hn.origin_disjoint (away_measurable D τ)
    hc.integrableOn_Icc (hi.mono_set hsub)] at hlarge
  by_contra! hb
  linarith [hlarge.trans (norm_add_le _ _),hb.1,hb.2]

theorem terminal_gain {A : Finset ℤ} {X c : ℝ} (hx : 0 < X) (ha : 0 < density A X)
    (hu : density A X ≤ 2/3) (hc : c ≤ 1/4) (hc' : c ≤ (log (3/2))^2/4)
    (ht : ∃ (x : ℤ) (n : ℕ), 0 < n ∧ Progression X x 1 n ∧ X/4 ≤ n ∧
        5/4*density A X ≤ density (pullback A x 1 n) n) :
    IntervalGain A X c := by
  obtain ⟨x,n,hn,hp,hl,hg⟩ := ht
  have hm := loss_lower ha hu
  have hm0 := log_pos (by norm_num : (1:ℝ)<3/2)
  have hl0 := hm0.trans_le hm
  refine ⟨x,n,hn,hp,le_trans ?_ hl,le_trans ?_ hg⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hc' hx.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0.le hm 2) hx.le]
  · exact mul_le_mul_of_nonneg_right (by linarith) ha.le

def Lemma_10_1 {h : ℤ[X]} (hi : IsIntersective h) : Prop :=
  ∃ F₀ : ℝ, 1 ≤ F₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (A : Finset ℤ), 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      A ⊆ box X → Avoids (auxiliary hi ℓ) ↑A →
      let α := density A X
      α ≤ 2/3 → F₀*densityThreshold h.natDegree ε X ≤ α →
      (∃ ξ : ℝ, |ξ| ≤ arcRadius C α X ∧ c*α^2*X^2 ≤ frequencyMass ε (arcCount ε C α) A ξ)
      ∨ IntervalGain A X c

theorem lemma_10_1_of_minor {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w)
    (hp : Lemma_5_4) (hA : FundamentalLemma) (hB : MinorEstimate hi w)
    (hmajor : Lemma_9_1 hi w) : Lemma_10_1 hi := by
  obtain ⟨F₀,hf,hminor⟩ := lemma_10_2_of_minor hi hk hs hB hmajor
  refine ⟨F₀,hf,?_⟩
  intro ε he
  obtain ⟨C₀,_,hminor'⟩ := hminor ε he
  let C := max 1 C₀
  have hC : 1 ≤ C := le_max_left _ _
  obtain ⟨K,hK,hloc⟩ := local_arc_bound hi hk hs hmajor he hC
  obtain ⟨c₀,hc₀,hgain⟩ := central_gain hi hp hC hK
  let c := min (min (1/4) ((log (3/2))^2/4)) (min c₀ (massConstant K))
  have hL := log_pos (by norm_num : (1:ℝ)<3/2)
  have hm := massConstant_pos hK
  have hc : 0 < c := by unfold c; positivity
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually_ge_atTop 1,
    endpoint_exists hi hk hs he,endpoint_bounds hi hk hs he,arc_parameters he hC hk,
    lemma_10_3 hi hk hs hw hA he,hminor' C (le_max_right _ _),hloc,
    equation_10_17 hi hk hs hw he hC] with X hx hlog hex hend harc hphys hmin hloc' haw
  intro ℓ A hℓ hle hsub hfree α hu hl
  have hx0 : 0 < X := by linarith
  have ht := densityThreshold_lower h.natDegree ε hlog
  have hlo : exp (-F ε X) ≤ α :=
    ht.trans ((le_mul_of_one_le_left ((exp_pos _).le.trans ht) hf).trans hl)
  have ha := (exp_pos _).trans_le hlo
  obtain ⟨Y,⟨hY,hxy⟩,_⟩ := hex ℓ hℓ hle
  have hy : 0 < Y := by linarith
  have hy' := (hend ℓ Y hℓ hle hy hxy).1
  rcases hphys ℓ Y A hℓ hle hy hsub hxy with hbig|hterm
  case inr =>
    exact Or.inr (terminal_gain hx0 ha hu ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) hterm)
  let D := arcCount ε C α
  let τ := arcRadius C α X
  let g := weightHat w (auxiliary hi ℓ) (sieveCutoff X) X Y
  have hg : Continuous g := continuous_weightHat _ _ _ _ _
  have hn : Narrow D τ := (harc α hlo hu).1
  have hsmall (ξ : ℝ) (hξ : ξ ∈ period τ \ majorSet D τ) : ‖g ξ‖ ≤ α/512*X := by
    apply hmin ℓ Y α ξ hℓ hle hy hxy hu hl
    rintro ⟨q,a,θ,hq,ha,he,hD,hθ⟩
    exact hξ.2 (hn.contains hξ.1 hq ha he hD hθ)
  have hlrg := equation_10_10 hi hs hℓ hx0 hsub hfree hbig (-(2*τ))
  have hmaj := equation_10_11 hx0 hsub hg (majorSet_measurable _ _) hn.subset hsmall hlrg
  rcases major_split hn hg hmaj with hc'|haw'
  · right
    apply IntervalGain.weaken hx0 (hgain A X g hx.le hsub hg ha hu _ hc')
      ((min_le_right _ _).trans (min_le_left _ _))
    intro ξ hξ
    simpa [qDecay,g] using hloc' ℓ 1 0 α Y ξ hℓ hle hlo hu hy hxy one_pos
      (by simpa using hn.hD) (by rw [Nat.cast_one]; exact ⟨0,1,by ring⟩) hξ
  · left
    have hlarge := haw ℓ Y A hℓ hy' hxy hsub hlo hu haw'
    have hlocal (p : ℕ × ℕ) (hp : p ∈ fractions D) (ξ : ℝ) (hξ : |ξ| ≤ τ) :
        ‖g (point p + ξ)‖ ≤ K*(X*bumpDecay ξ X*qDecay 2 ε p.1) + density A X*X/4096 := by
      obtain ⟨q,a⟩ := p
      obtain ⟨hq,hqd,_,_,hcop⟩ := mem_fractions.mp hp
      have hc' : IsCoprime (a:ℤ) (q:ℤ) := Int.isCoprime_iff_nat_coprime.mpr
        (by simpa using hcop)
      simpa only [point,Int.cast_natCast] using hloc' ℓ q a α Y ξ hℓ hle hlo hu hy hxy
        (by omega) hqd hc' hξ
    obtain ⟨ξ,hξ,hfr⟩ := weighted_frequency hx0 ha hn hK hg hlocal hlarge
    refine ⟨ξ,hξ,le_trans ?_ hfr⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _)) (sq_nonneg _)

theorem lemma_10_1 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w)
    (hp : Lemma_5_4) (hA : FundamentalLemma) (hB : Theorem_B_ii hi)
    (hmajor : Lemma_9_1 hi w) : Lemma_10_1 hi :=
  lemma_10_1_of_minor hi hk hs hw hp hA (lemma_8_3 hi hk hs hw hB) hmajor

end GroupIntersective
