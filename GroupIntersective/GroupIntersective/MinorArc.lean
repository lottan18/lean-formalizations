import GroupIntersective.ArcInvert

/-! Section 10. A frequency is represented by a real number. The
integer numerator may be translated by a multiple of q, so this
defines precisely the periodic preimage of the union on the torus. -/
noncomputable section
open Real Filter Polynomial GroupIntersective.Sieve
namespace GroupIntersective

def MajorArc (ε C α X ξ : ℝ) : Prop :=
  ∃ (q : ℕ) (a : ℤ) (θ : ℝ), 0 < q ∧ IsCoprime a (q:ℤ) ∧
    ξ = a/(q:ℝ)+θ ∧ (q:ℝ) ≤ C*α^(-(2+ε)) ∧ |θ| ≤ arcRadius C α X

theorem lemma_10_2_of_minor {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hB : MinorEstimate hi w)
    (hmajor : Lemma_9_1 hi w) :
    ∃ F₀ : ℝ, 1 ≤ F₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C₁ : ℝ, C₀ ≤ C₁ →
      ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (Y α ξ : ℝ), 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      let f := auxiliary hi ℓ
      let U := sieveCutoff X
      0 < Y → evalR f Y = X → α ≤ 2/3 → F₀*densityThreshold h.natDegree ε X ≤ α →
      ¬MajorArc ε C₁ α X ξ → ‖weightHat w f U X Y ξ‖ ≤ α/512*X := by
  obtain ⟨F₀,hf,hsize⟩ := equation_10_3_of_minor hi hk hs hB
  refine ⟨F₀,hf,?_⟩
  intro ε he
  obtain ⟨C,hc,hbound⟩ := hmajor ε he
  obtain ⟨B,hb,hsharp⟩ := lemma_7_1 hi hk
  let M := 1024*C
  let C₀ := max (M^(2+ε)) (widthConstant M)
  have hm : 0 < M := by unfold M; positivity
  have hk0 : 0 < (h.natDegree:ℝ)+ε := by positivity
  refine ⟨C₀,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro C₁ hC₁
  filter_upwards [eventually_gt_atTop 1,hsize ε he,hbound,majorError_small hi hk he hc,
    sharp_small he hk0 (by positivity : 0 < (B:ℝ)*M^((h.natDegree:ℝ)+ε))]
    with X hx hminor hmajorX herror hsmall
  intro ℓ Y α ξ hℓ hle f U hy heq ha hα hnot
  by_contra! hlarge
  have hx0 : 0 < X := by linarith
  obtain ⟨hα0,q,a,θ,hq,hcop,hξ,hqx,hθ,hshort,hlog⟩ :=
    hminor ℓ Y α ξ hℓ hle hy heq ha hα hlarge.le
  have ha0 := (exp_pos _).trans_le hα0
  let Q := sharp f U q
  rw [hξ] at hlarge
  have hu (n : ℕ) (hn : n = h.natDegree ∨ (n = 2 ∧ (Q:ℝ) ≤ U)) :
      |θ| ≤ arcRadius (widthConstant M) α X ∧ (q:ℝ) ≤ arcLimit n ε M α :=
    invert_arc he hq hx0 hm ha0 ha (envelope_of_major hx0 hlarge.le
      ((herror ℓ q Y hℓ hlog).trans hα0)
      (hmajorX ℓ q n a Y θ hℓ hle hq hcop hy heq hqx hθ (hshort.trans hlog) hn))
  obtain ⟨hwidth,hweak⟩ := hu _ (Or.inl rfl)
  have hQ : (Q:ℝ) ≤ U := calc
    _ ≤ (q:ℝ)*B := by exact_mod_cast (hsharp ℓ hℓ U q hq).2
    _ ≤ arcLimit h.natDegree ε M α * B := mul_le_mul_of_nonneg_right hweak (by positivity)
    _ = B*M^((h.natDegree:ℝ)+ε)*α^(-((h.natDegree:ℝ)+ε)) := by unfold arcLimit; ring
    _ ≤ _ := hsmall α hα0
  have hstrong := (hu 2 (Or.inr ⟨rfl,hQ⟩)).2
  rw [arcLimit,Nat.cast_ofNat] at hstrong
  apply hnot
  refine ⟨q,a,θ,hq,hcop,hξ,hstrong.trans ?_,hwidth.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hC₁) (by positivity)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC₁) (sq_nonneg _)) hx0.le

theorem lemma_10_2 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w) (hB : Theorem_B_ii hi)
    (hmajor : Lemma_9_1 hi w) :
    ∃ F₀ : ℝ, 1 ≤ F₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C₁ : ℝ, C₀ ≤ C₁ →
      ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (Y α ξ : ℝ), 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      let f := auxiliary hi ℓ
      let U := sieveCutoff X
      0 < Y → evalR f Y = X → α ≤ 2/3 → F₀*densityThreshold h.natDegree ε X ≤ α →
      ¬MajorArc ε C₁ α X ξ → ‖weightHat w f U X Y ξ‖ ≤ α/512*X :=
  lemma_10_2_of_minor hi hk hs (lemma_8_3 hi hk hs hw hB) hmajor

end GroupIntersective
