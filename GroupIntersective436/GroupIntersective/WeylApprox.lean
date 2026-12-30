import GroupIntersective.WeylLoss

/-! Lemma 8.2. Keep $Z^k$ in the approximation error and then
absorb it into an arbitrary positive power of N. -/
noncomputable section
open Polynomial Real Filter
namespace GroupIntersective

theorem weylCutoff_small {ε c R : ℝ} (he : 0 < ε) (hc : 0 < c) (hR : 0 < R) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, R * (weylCutoff ε X)^k ≤ X^c := by
  let b := modulusExponent ε
  have hb : 0 < 1-b := by
    dsimp [b]
    rw [modulusExponent_eq he]
    linarith [(exponent_bounds he).2]
  have ht := (tendsto_rpow_atTop hb).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop
      (2*log R/c), ht.eventually_ge_atTop (2*k/c)] with X hX h₁ h₂
  change 2*(k:ℝ)/c ≤ (log X)^(1-b) at h₂
  have hx := log_pos hX
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h₂) (by positivity : 0 ≤ (log X)^b)
  rw [mul_right_comm _ c,← Real.rpow_add hx, sub_add_cancel,Real.rpow_one] at hm
  rw [weylCutoff,← exp_nat_mul,Real.rpow_def_of_pos (by linarith) c,
    ← exp_log hR,← exp_add,exp_le_exp]
  dsimp only [b] at hm
  linarith [(div_le_iff₀ hc).mp h₁]

theorem cutoff_ge {ε X : ℝ} (he : 0 < ε) (hX : 1 ≤ log X) : 2 ≤ weylCutoff ε X := by
  rw [weylCutoff,modulusExponent_eq he]
  have := (exponent_bounds he).1
  exact exp_one_gt_two.le.trans (exp_le_exp.mpr (one_le_rpow hX (by positivity)))

def weylThreshold (k : ℕ) (E X b N ε : ℝ) :=
  2*E * (logWeight k X * exp (-F ε X) +
    weylT k X b N * (weylCutoff ε X/N)^(((2:ℝ)^k)⁻¹))

/-- The lower range a X^β ≤ N includes (8.3), with β=1/k-r₀.
The arbitrarily small positive η makes the o(1) exponent explicit. -/
theorem lemma_8_2 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (ha : 0 < h.leadingCoeff) (hB : Theorem_B_ii hi) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ ε a β η : ℝ, 0 < ε → 0 < a → 0 < β → 0 < η →
      ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (N θ δ : ℝ), 0 < ℓ → a*X^β ≤ N →
      let k := h.natDegree
      let b := ((auxiliary hi ℓ).leadingCoeff:ℝ)
      let T := weylT k X b N
      δ*N ≤ ‖weylSum (auxiliary hi ℓ) (sieveCutoff X) N θ‖ →
      weylThreshold k E X b N ε ≤ δ →
      ∃ (q : ℕ) (r : ℤ), 0 < q ∧ IsCoprime r (q:ℤ) ∧
        (q:ℝ) ≤ (4*E*T/δ)^(2^k:ℕ) ∧
        |q*θ-r| ≤ (4*E*T/δ)^(2^k:ℕ) * (N^η/N^k) := by
  obtain ⟨E₀,hE₀,hW⟩ := hB
  let E := max 1 E₀
  have hE : 1 ≤ E := le_max_left _ _
  have hE0 : 0 < E := by linarith
  refine ⟨E,hE,?_⟩
  intro ε a β η he hapos hb heta
  let k := h.natDegree
  let K : ℕ := 2^k
  have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    weylCutoff_small he hb (by positivity : 0 < (2:ℝ)^K/a) 1,
    weylCutoff_small he (mul_pos hb heta) (by positivity : 0 < (a^η)⁻¹) k]
    with X hX hlog hbig htiny
  intro ℓ N θ δ hℓ hN _ b T hsum hl
  let Z := weylCutoff ε X
  have hZ : 2 ≤ Z := cutoff_ge he hlog
  have hZ0 : 0 < Z := by linarith
  have hNZ : (2:ℝ)^K*Z ≤ N := by
    rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hapos,mul_comm _ a] at hbig
    exact hbig.trans hN
  have hN' : 2 ≤ N := hZ.trans ((le_mul_of_one_le_left hZ0.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hNZ)
  have hN0 : 0 < N := by linarith
  have hsmall : Z^k ≤ N^η := by
    rw [inv_mul_le_iff₀ (by positivity),Real.rpow_mul (by linarith),← Real.mul_rpow
      hapos.le (by positivity)] at htiny
    exact htiny.trans (Real.rpow_le_rpow (by positivity) hN heta.le)
  have hδ : δ ≤ 1 := by
    apply le_of_mul_le_mul_right _ hN0
    rw [one_mul]
    exact hsum.trans (weylSum_le _ hN0.le _ _)
  have hbone : 1 ≤ b := by
    unfold b
    have hh := auxiliary_leading_pos hi hℓ ha
    exact_mod_cast (show (1:ℤ) ≤ (auxiliary hi ℓ).leadingCoeff from hh)
  have hT : 1 ≤ T := weylT_ge hk hlog hbone hN'
  have hh : 0 ≤ logWeight k X * exp (-F ε X) := by
    have hx : 0 < log X := by linarith
    unfold logWeight
    positivity
  have hK' : (K:ℝ) = (2:ℝ)^k := by simp [K]
  have haux : 2*E*(logWeight k X*exp (-F ε X) + T*(Z/N)^((K:ℝ)⁻¹)) ≤ δ := by
    rw [hK']
    exact hl
  have hw : ∀ (r : ℤ) (q : ℕ), 0 < q → (q:ℝ) ≤ N^k → IsCoprime r (q:ℤ) →
      |θ - r/(q:ℝ)| < ((q:ℝ)^2)⁻¹ →
      δ ≤ E * (logWeight k X * exp (-F ε X) + T * (((q:ℝ)⁻¹)^((K:ℝ)⁻¹) +
        (Z/N)^((K:ℝ)⁻¹) + (q * Z^k/N^k)^((K:ℝ)⁻¹))) := by
    intro r q hq hle hc hclose
    have hu := hW ℓ N (sieveCutoff X) Z θ r q hℓ hN' (cutoff_bounds hlog k).1 hZ hq hc hclose
    have hx := equation_8_8 hq hle hbone hN' hlog hZ0 (cutoff_ratio hlog he)
    have hu' := hu.trans (mul_le_mul_of_nonneg_left hx hE₀.le)
    rw [← mul_assoc,mul_right_comm E₀] at hu'
    rw [hK']
    have hT0 : 0 < T := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right (show E₀ ≤ E from le_max_right _ _)
      (by positivity))
    exact le_of_mul_le_mul_right (hsum.trans hu') hN0
  obtain ⟨q,r,hq,hc,hden,hr⟩ := invert_weyl hk hK hE0 (by linarith : 0 < T)
    (one_le_mul_of_one_le_of_one_le hE hT) hh hN' hZ ((le_div_iff₀ hZ0).mpr hNZ) haux hδ hw
  have hδ0 : 0 < δ := by
    have hT0 : 0 < T := by linarith
    exact lt_of_lt_of_le (by positivity) haux
  refine ⟨q,r,hq,hc,hden,hr.trans ?_⟩
  rw [div_pow Z N]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsmall (by positivity)) (by positivity)

end GroupIntersective
