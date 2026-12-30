import GroupIntersective.ClassicalProgression

/-! Section 11. For any fixed lower cutoff c, the classical alternative
of Proposition 5.1 holds for all sufficiently large choices of C. -/
noncomputable section
open Real Finset Polynomial Filter
namespace GroupIntersective

theorem F_tendsto {ε : ℝ} (he : 0 < ε) : Tendsto (F ε) atTop atTop :=
  (tendsto_rpow_atTop (exponent_bounds he).1).comp tendsto_log_atTop

theorem threshold_exp {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, C*densityThreshold k ε X ≤ exp (-(1/2)*F ε X) := by
  let d := 2*exp 1*k
  have hd : 0 ≤ d := by unfold d; positivity
  have hslow := (Subpower.const (show 0 ≤ 4*d by positivity)).mul Subpower.log
  filter_upwards [eventually_gt_atTop 1,(F_tendsto he).eventually_ge_atTop (4*log C),
    tendsto_log_atTop.eventually (hslow (exponent ε) (exponent_bounds he).1)] with X hx hbig h
  have hx' := log_pos hx
  rw [densityThreshold,← log_le_log_iff (by positivity) (by positivity),
    log_mul hC.ne' (by positivity),log_mul (by positivity) (by positivity),
    log_rpow hx',log_exp,log_exp]
  have hh : 4*d*log (log X) ≤ F ε X := h.2
  unfold d at hh
  linarith

theorem equation_11_1 {F₀ ε c : ℝ} (hf : 1 ≤ F₀) (he : 0 < ε)
    (hc : 0 < c) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, F₀*densityThreshold k ε X ≤ c := by
  filter_upwards [threshold_exp (by linarith : 0 < F₀) he k,
    (F_tendsto he).eventually_ge_atTop (-2*log c)] with X hs hb
  exact hs.trans ((le_log_iff_exp_le hc).mp (by linarith))

def ClassicalCase {h : ℤ[X]} (hi : IsIntersective h) (ε c C : ℝ) : Prop :=
  ∀ (X : ℝ) (ℓ : ℕ) (A : Finset ℤ), C ≤ X → 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
    A ⊆ box X → Avoids (auxiliary hi ℓ) ↑A →
    let α := density A X
    c < α → α ≤ 2/3 →
    ∃ (q n : ℕ) (x : ℤ), 0 < q ∧ 0 < n ∧ Progression X x (scale hi q) n ∧
      α^C * X ≤ n ∧ α + α^C ≤ density (pullback A x (scale hi q) n) n

theorem classical_case {h : ℤ[X]} (hi : IsIntersective h)
    (hp : Lemma_5_4) (hm : Lemma_10_1 hi) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∀ᶠ C : ℝ in atTop, ClassicalCase hi ε c C := by
  obtain ⟨F₀,hf,hm'⟩ := hm
  obtain ⟨C₁,c₁,hC,hc₁,hfm⟩ := hm' ε he
  obtain ⟨b,hb,hprog⟩ := classical_progression hi hp he hC hc₁
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 (((((equation_11_1 hf he hc h.natDegree).and
    (tendsto_log_atTop.eventually_ge_atTop 1)).and hfm).and hprog).and (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop X₀,absorb_power hb (classicalPower h.natDegree ε),
    absorb_power hb (3+ε)] with C hlarge h1 h2
  intro X ℓ A hx hℓ hle hA hfree α hα hu
  obtain ⟨⟨⟨⟨hthr,hlog⟩,hfm'⟩,hprog'⟩,hx0⟩ := hX₀ X (hlarge.trans hx)
  have ha := hc.trans hα
  have ht := densityThreshold_lower h.natDegree ε hlog
  have hl : F₀*densityThreshold h.natDegree ε X ≤ α := hthr.trans hα.le
  have hlo := ht.trans ((le_mul_of_one_le_left ((exp_pos _).le.trans ht) hf).trans hl)
  obtain ⟨q,n,x,hq,hn,hP,hs,hg⟩ := hprog' A hA hlo hu (hfm' ℓ A hℓ hle hA hfree hu hl)
  exact ⟨q,n,x,hq,hn,hP,(mul_le_mul_of_nonneg_right (h1 α ha hu) hx0.le).trans hs,
    (add_le_add le_rfl (h2 α ha hu)).trans hg⟩

end GroupIntersective
