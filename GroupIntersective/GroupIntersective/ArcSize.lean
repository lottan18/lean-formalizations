import GroupIntersective.RiceInterface
import GroupIntersective.ArcLoss

/-! Equation (10.3). Use Lemma 8.3 and check the range of Lemma 9.1. -/
noncomputable section
open Real Filter Polynomial GroupIntersective.Sieve
namespace GroupIntersective

def densityThreshold (k : ℕ) (ε X : ℝ) :=
  (log X)^(2*exp 1*k) * exp (-F ε X)

theorem densityThreshold_eq (k : ℕ) (ε : ℝ) {X : ℝ} (hx : 1 < X) :
    densityThreshold k ε X = logWeight k X * logWeight k X * exp (-F ε X) := by
  rw [densityThreshold,logWeight,← Real.rpow_add (log_pos hx)]
  ring_nf

theorem densityThreshold_lower (k : ℕ) (ε : ℝ) {X : ℝ} (hx : 1 ≤ log X) :
    exp (-F ε X) ≤ densityThreshold k ε X :=
  le_mul_of_one_le_left (exp_pos _).le (one_le_rpow hx (by positivity))

theorem apply_threshold {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ℓ : ℕ) (X α ε : ℝ), 0 < ℓ → 1 < X → 1 ≤ log X →
      C*densityThreshold h.natDegree ε X ≤ α →
      exp (-F ε X) ≤ α ∧ D*(logWeight h.natDegree X*exp (-F ε X)) ≤
        α/512/J (auxiliary hi ℓ) (sieveCutoff X) := by
  obtain ⟨A,ha,hj⟩ := J_le hi hk
  let C := max 1 (512*D*A)
  have hc : 1 ≤ C := le_max_left _ _
  refine ⟨C,hc,?_⟩
  intro ℓ X α ε hℓ hx hlog hα
  let k := h.natDegree
  have ht := densityThreshold_lower k ε hlog
  have hl := log_pos hx
  have hw : 0 < logWeight k X := by unfold logWeight; positivity
  have hJ := J_pos (show 2 ≤ (auxiliary hi ℓ).natDegree by rwa [auxiliary_degree hi hℓ]) (sieveCutoff X)
  have hk' : ((k-1:ℕ):ℝ) ≤ exp 1*k := (Nat.cast_le.mpr (Nat.sub_le k 1)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr zero_le_one))
  have hJ' := (hj ℓ hℓ X hlog).trans (mul_le_mul_of_nonneg_left
    (show (log X)^(k-1) ≤ logWeight k X by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hlog hk') ha.le)
  refine ⟨ht.trans ((le_mul_of_one_le_left ((exp_pos _).le.trans ht) hc).trans hα),?_⟩
  rw [le_div_iff₀ hJ,le_div_iff₀ (by norm_num : (0:ℝ)<512)]
  apply le_trans _ ((mul_le_mul_of_nonneg_right (le_max_right _ _) ((exp_pos _).le.trans ht)).trans hα)
  rw [densityThreshold_eq k ε hx]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJ' (by positivity : 0 ≤ D*(logWeight k X*exp (-F ε X))))
    (by norm_num : (0:ℝ) ≤ 512))
  unfold k
  exact le_of_eq (by ring)

theorem threshold_power {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) (n : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ α : ℝ, exp (-F ε X) ≤ α →
      X^(c/3)/(α/512)^n < X^c := by
  have ht := ((Subpower.const (by norm_num : (0:ℝ) ≤ 512)).mul (Subpower.weyl he)).pow n
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually_ge_atTop 1,
    ht (c/3) (by positivity)] with X hx hlog hm
  intro α hα
  have ha := (exp_pos _).trans_le hα
  have hx0 : 0 < X := by linarith
  have hz : (α/512)⁻¹ ≤ 512*weylCutoff ε X := by
    rw [inv_div,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (one_div_le_one_div_of_le (exp_pos _) hα |>
      (show 1/α ≤ 1/exp (-F ε X) → α⁻¹ ≤ (exp (-F ε X))⁻¹ by simp only [one_div]; exact id)).trans
    rw [← Real.exp_neg,neg_neg,F,weylCutoff,modulusExponent_eq he]
    exact exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hlog (by linarith))
  rw [div_eq_mul_inv,← inv_pow]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) hz n).trans hm.2) (by positivity))
  rw [← Real.rpow_add hx0]
  exact Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)

theorem equation_10_3_of_minor {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hB : MinorEstimate hi w) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (Y α ξ : ℝ), 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      let f := auxiliary hi ℓ
      let U := sieveCutoff X
      let c := majorPower h.natDegree
      0 < Y → evalR f Y = X → α ≤ 2/3 → C*densityThreshold h.natDegree ε X ≤ α →
      α/512*X ≤ ‖weightHat w f U X Y ξ‖ →
      exp (-F ε X) ≤ α ∧ ∃ (q : ℕ) (a : ℤ) (θ : ℝ), 0 < q ∧ IsCoprime a (q:ℤ) ∧
        ξ = a/(q:ℝ)+θ ∧ (q:ℝ) < X^c ∧ |θ| ≤ X^(-1+c) ∧
        2*sieveC*log U*log (log U) ≤ c*log X ∧ c*log X ≤ log (Y/q) := by
  obtain ⟨D,hD,hminor⟩ := hB
  obtain ⟨C,hc,happ⟩ := apply_threshold hi hk hD
  refine ⟨C,hc,?_⟩
  intro ε he
  let d := majorPower h.natDegree
  have hd : 0 < d := majorPower_pos hk
  let k := h.natDegree
  let K := (2^k:ℕ)
  have hβ : (d*2)*h.natDegree < 1 := by
    have hk0 : 0 < h.natDegree := by omega
    unfold d majorPower
    field_simp
    norm_num
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually_ge_atTop 1,
    hminor ε (d/3) he (by positivity),threshold_power he hd K,threshold_power he hd (K+k),
    sieve_length hd,endpoint_lower hi hk hs he hβ] with X hx hlog hlarge hqpow herr hsieve hend
  intro ℓ Y α ξ hℓ hle f U _ hy heq ha hα hg
  obtain ⟨h0,hsum⟩ := happ ℓ X α ε hℓ hx hlog hα
  have hx0 : 0 < X := by linarith
  have ha0 := (exp_pos _).trans_le h0
  obtain ⟨q,a,hq,hcop,hqb,herrb⟩ := hlarge ℓ Y (α/512) ξ hℓ hle hy heq
    (by positivity) (by linarith) hsum hg
  have hqx : (q:ℝ) < X^d := hqb.trans_lt (hqpow α h0)
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  let θ := ξ-a/(q:ℝ)
  refine ⟨h0,q,a,θ,hq,hcop,by unfold θ; ring,hqx,?_,hsieve,?_⟩
  · have ht : (q:ℝ)*θ = q*ξ-a := by
      unfold θ
      rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
    calc
      _ ≤ (q:ℝ)*|θ| := le_mul_of_one_le_left (abs_nonneg _) hq1
      _ = |(q:ℝ)*ξ-a| := by rw [← ht,abs_mul,abs_of_pos (by positivity : 0 < (q:ℝ))]
      _ ≤ _ := herrb
      _ = (X^(d/3)/(α/512)^(K+k))/X := by ring
      _ ≤ X^d/X := div_le_div_of_nonneg_right (herr α h0).le hx0.le
      _ = _ := by rw [← Real.rpow_sub_one hx0.ne',show -1+majorPower h.natDegree = d-1 by unfold d; ring]
  · have hlow := hend ℓ Y hℓ hle hy heq
    have hsize : X^d ≤ Y/q := by
      rw [le_div_iff₀ (by positivity)]
      apply le_trans (mul_le_mul_of_nonneg_left hqx.le (by positivity : 0 ≤ X^d))
      rw [← Real.rpow_add hx0,← mul_two]
      exact hlow
    simpa only [log_rpow hx0] using log_le_log (by positivity : 0 < X^d) hsize

theorem equation_10_3 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w) (hB : Theorem_B_ii hi) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (Y α ξ : ℝ), 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      let f := auxiliary hi ℓ
      let U := sieveCutoff X
      let c := majorPower h.natDegree
      0 < Y → evalR f Y = X → α ≤ 2/3 → C*densityThreshold h.natDegree ε X ≤ α →
      α/512*X ≤ ‖weightHat w f U X Y ξ‖ →
      exp (-F ε X) ≤ α ∧ ∃ (q : ℕ) (a : ℤ) (θ : ℝ), 0 < q ∧ IsCoprime a (q:ℤ) ∧
        ξ = a/(q:ℝ)+θ ∧ (q:ℝ) < X^c ∧ |θ| ≤ X^(-1+c) ∧
        2*sieveC*log U*log (log U) ≤ c*log X ∧ c*log X ≤ log (Y/q) :=
  equation_10_3_of_minor hi hk hs (lemma_8_3 hi hk hs hw hB)

end GroupIntersective
