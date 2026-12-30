import GroupIntersective.MajorScale

/-! Lemma 9.1. The exact use of the contested sentence of §6
is isolated in exceptional_of_section_six. -/
noncomputable section
open Real Polynomial Filter GroupIntersective.Sieve
namespace GroupIntersective

def majorError (U Y : ℝ) (q : ℕ) := exp (-(1/8) * log (Y/q) / log U)

theorem large_cutoff : ∀ᶠ X : ℝ in atTop, 3 ≤ sieveCutoff X := by
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp Real.tendsto_log_atTop
  exact (Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop 3

theorem arcError_le {U X Y H : ℝ} {q Q ℓ k : ℕ} (hx : 1 < X) (hu : 3 ≤ U)
    (hy : 0 < Y) (hyx : Y ≤ X) (hq : 0 < q) (hl : log (Y/q)/2 ≤ log (H/Q))
    (hs : (ℓ:ℝ)^k ≤ X^((1:ℝ)/2)) :
    X*arcError U (H/Q)+(ℓ:ℝ)^k ≤ 2*(X*majorError U Y q) := by
  have hx0 : 0 < X := by linarith
  have hx' := log_pos hx
  have hU : 1 ≤ log U := log_three_gt.le.trans (log_le_log (by norm_num) hu)
  have hu0 : 0 < log U := by linarith
  have hupper : log (Y/q) ≤ log X :=
    log_le_log (by positivity) ((div_le_self hy.le (by exact_mod_cast hq)).trans hyx)
  have h1 : arcError U (H/Q) ≤ majorError U Y q :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hu0.le)
  have h2 : X^((1:ℝ)/2) ≤ X*majorError U Y q := by
    rw [Real.rpow_def_of_pos hx0,majorError]
    conv_rhs => lhs; rw [← exp_log hx0]
    rw [← exp_add,exp_le_exp]
    have ht : -(1/2)*log X ≤ -(1/8)*log (Y/q)/log U := by
      rw [le_div_iff₀ hu0]
      nlinarith
    linarith
  rw [two_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hx0.le) (hs.trans h2)

def Lemma_9_1 {h : ℤ[X]} (hi : IsIntersective h) (w : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop, ∀ (ℓ q n : ℕ) (a : ℤ) (Y θ : ℝ),
      0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X → 0 < q → IsCoprime a (q:ℤ) →
      let f := auxiliary hi ℓ
      let U := sieveCutoff X
      let Q := sharp f U q
      0 < Y → evalR f Y = X → (q:ℝ) < X^majorPower h.natDegree →
      |θ| ≤ X^(-1+majorPower h.natDegree) →
      2*sieveC*log U*log (log U) ≤ log (Y/q) →
      n = h.natDegree ∨ (n = 2 ∧ (Q:ℝ) ≤ U) →
      ‖weightHat w f U X Y (a/(q:ℝ)+θ)‖ ≤
        C*(X*bumpDecay θ X*qDecay n ε q + J f U*X*majorError U Y q)

theorem lemma_9_1_of_exceptional {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w) (hA : FundamentalLemma)
    (hB : Theorem_B_i hi) (hP : ExceptionalProduct hi) : Lemma_9_1 hi w := by
  intro ε he
  obtain ⟨K,hK,hbound⟩ := equation_9_7 hi hk hs hw hA
  obtain ⟨D,hD,hmain⟩ := majorMain_decay hi hk hw hB hP he
  refine ⟨D+2*K,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,large_cutoff,endpoint_bounds hi hk hs he,
    equation_9_1 hi hk hs he,
    weylCutoff_small he (show (0:ℝ) < 1/2 by norm_num) one_pos (h.natDegree-1)]
    with X hx hu hend hscale hsm
  intro ℓ q n a Y θ hℓ hle hq ha f U Q hy heq hqx hθ hl hn
  let R := ⌈1+|θ| *X⌉₊
  let H := (Y-1)/R
  have hU : 3 ≤ U := hu
  have hx0 : 0 < X := by linarith
  obtain ⟨hY,hyx,_⟩ := hend ℓ Y hℓ hle hy heq
  obtain ⟨hh,hr,hR,hlog⟩ := hscale ℓ q Y U θ hℓ hle hy heq hq hqx hθ
  have hlog' : sieveC*log U*log (log U) ≤ log (H/Q) :=
    le_trans (show sieveC*log U*log (log U) ≤ log (Y/q)/2 by linarith) hlog
  have he' := hbound ℓ q R X Y H U θ a hℓ hq hY hh hr hR hU hlog' heq
  have hs' : (ℓ:ℝ)^(h.natDegree-1) ≤ X^((1:ℝ)/2) :=
    (pow_le_pow_left₀ (by positivity) hle _).trans (by simpa using hsm)
  have herr := arcError_le hx hU hy hyx hq hlog hs'
  have hJ : 0 < J f U := J_pos (by unfold f; rwa [auxiliary_degree hi hℓ]) U
  have hm := hmain ℓ q n a U X θ hℓ hq ha (by linarith) hx0 hn
  have hb := he'.trans (mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ K*J f U))
  apply le_trans (norm_le_norm_sub_add _ _)
  apply (add_le_add hb hm).trans
  have h1 : 0 < bumpDecay θ X := exp_pos _
  have h2 : 0 < qDecay n ε q := by unfold qDecay; positivity
  have h3 : 0 < majorError U Y q := exp_pos _
  have ht : 0 ≤ D*(J f U*X*majorError U Y q) := by positivity
  have ht' : 0 ≤ 2*K*(X*bumpDecay θ X*qDecay n ε q) := by positivity
  linarith

theorem lemma_9_1_printed {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w) (hA : FundamentalLemma)
    (hB : Theorem_B_i hi) (hj : SectionSixBound hi) : Lemma_9_1 hi w :=
  lemma_9_1_of_exceptional hi hk hs hw hA hB (exceptional_of_section_six hi hk hj)

end GroupIntersective
