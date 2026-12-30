import GroupIntersective.Arcs

/-! Uniform parameter checks for both uses of Lemma 9.1 in Lemma 10.1. -/
noncomputable section
open Real Polynomial Finset Filter GroupIntersective.Sieve
namespace GroupIntersective

def arcCount (ε C α : ℝ) := C*α^(-(2+ε))

theorem loss_lower {α : ℝ} (ha : 0 < α) (hu : α ≤ 2/3) : log (3/2) ≤ loss α :=
  log_le_log (by norm_num) ((le_div_iff₀ ha).mpr (by linarith))

theorem loss_upper {X α ε : ℝ} (he : 0 < ε) (hx : 1 ≤ log X)
    (hl : exp (-F ε X) ≤ α) : loss α ≤ log X := by
  have ha := (exp_pos _).trans_le hl
  have h := log_le_log (exp_pos _) hl
  rw [log_exp] at h
  rw [loss,one_div,log_inv]
  exact (show -log α ≤ F ε X by linarith).trans
    (rpow_le_self_of_one_le hx (by linarith [(exponent_bounds he).2]))

theorem cutoff_le_weyl {X ε : ℝ} (he : 0 < ε) (hx : 1 ≤ log X) :
    sieveCutoff X ≤ weylCutoff ε X := by
  rw [sieveCutoff,weylCutoff,modulusExponent_eq he]
  exact exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hx (by linarith [(exponent_bounds he).1]))

theorem arc_parameters {ε C : ℝ} (he : 0 < ε) (hC : 1 ≤ C) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ X : ℝ in atTop, ∀ α : ℝ, exp (-F ε X) ≤ α → α ≤ 2/3 →
      let D := arcCount ε C α
      let τ := arcRadius C α X
      Narrow D τ ∧ D < X^majorPower k ∧ τ ≤ X^(-1+majorPower k) := by
  let d := majorPower k
  have hd : 0 < d := majorPower_pos hk
  have hd' : d*3 < 1 := by
    have ht : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hk' : 0 < k := by omega
    unfold d majorPower
    field_simp
    linarith
  have hc : 0 < C := by linarith
  have hlog := ((Subpower.const hc.le).mul (Subpower.log.pow 2))
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually_ge_atTop 1,
    sharp_small he (show 0 < 2+ε by positivity) hc,
    Subpower.weyl he (d/2) (by positivity),hlog d hd,
    (tendsto_rpow_atTop (sub_pos.mpr hd')).eventually (eventually_gt_atTop 4)]
    with X hx hln hsharp hsmall hlogx hbig
  intro α hl hu D τ
  have hx0 : 0 < X := by linarith
  have ha := (exp_pos _).trans_le hl
  have hL := loss_lower ha hu
  have hl0 : 0 < loss α := (log_pos (by norm_num : (1:ℝ)<3/2)).trans_le hL
  have hD : 1 ≤ D := by
    apply one_le_mul_of_one_le_of_one_le hC
    rw [Real.rpow_neg ha.le]
    exact one_le_inv₀ (by positivity) |>.mpr
      (Real.rpow_le_one ha.le (by linarith) (by positivity))
  have ht : 0 < τ := by unfold τ arcRadius; positivity
  have hD' : D < X^d := by
    refine lt_of_le_of_lt ((hsharp α hl).trans ((cutoff_le_weyl he hln).trans hsmall.2)) ?_
    exact Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
  have htx : τ ≤ X^d/X := div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le (loss_upper he hln hl) 2)
      hc.le).trans hlogx.2) hx0.le
  refine ⟨⟨hD,ht,?_⟩,hD',by rw [show -1+majorPower k = d-1 by unfold d;ring,
    Real.rpow_sub_one hx0.ne']; exact htx⟩
  have hd0 : 0 < D := by linarith
  calc
    _ ≤ 4*(X^d/X)*(X^d)^2 := by gcongr
    _ = 4*X^(d*3)/X := by
      rw [show d*3 = d+(d+d) by ring,Real.rpow_add hx0,Real.rpow_add hx0]
      ring
    _ < _ := by
      rw [div_lt_one hx0,← lt_div_iff₀ (by positivity : 0 < X^(d*3))]
      simpa only [Real.rpow_sub hx0,Real.rpow_one] using hbig

theorem local_arc_bound {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hmajor : Lemma_9_1 hi w)
    {ε C : ℝ} (he : 0 < ε) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ (ℓ q : ℕ) (a : ℤ) (α Y θ : ℝ),
      0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X → exp (-F ε X) ≤ α → α ≤ 2/3 →
      0 < Y → evalR (auxiliary hi ℓ) Y = X → 0 < q → (q:ℝ) ≤ arcCount ε C α →
      IsCoprime a (q:ℤ) → |θ| ≤ arcRadius C α X →
      ‖weightHat w (auxiliary hi ℓ) (sieveCutoff X) X Y (a/(q:ℝ)+θ)‖ ≤
        K*(X*bumpDecay θ X*qDecay 2 ε q) + α*X/4096 := by
  obtain ⟨K,hK,hmaj⟩ := hmajor ε he
  obtain ⟨B,hB,hsharp⟩ := lemma_7_1 hi hk
  have hc : 0 < C := by linarith
  let d := majorPower h.natDegree
  have hd : 0 < d := majorPower_pos hk
  have hβ : (d*2)*h.natDegree < 1 := by
    have hk0 : 0 < h.natDegree := by omega
    unfold d majorPower
    field_simp
    norm_num
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_gt_atTop 1,hmaj,arc_parameters he hC hk,
    sharp_small he (show 0 < 2+ε by positivity) (show 0 < B*C by positivity),
    majorError_small hi hk he (by positivity : 0 < 4*K),endpoint_lower hi hk hs he hβ,
    sieve_length hd] with X hx hm hp hqsharp herr hend hlen
  intro ℓ q a α Y θ hℓ hle hl hu hy heq hq hqd ha ht
  obtain ⟨_,hD,hτ⟩ := hp α hl hu
  let f := auxiliary hi ℓ
  let U := sieveCutoff X
  have hx0 : 0 < X := by linarith
  have hqx := hqd.trans_lt hD
  have hlog : d*log X ≤ log (Y/q) := by
    have hlow := hend ℓ Y hℓ hle hy heq
    have hsize : X^d ≤ Y/q := by
      rw [le_div_iff₀ (by positivity)]
      apply le_trans (mul_le_mul_of_nonneg_left hqx.le (by positivity : 0 ≤ X^d))
      rw [← Real.rpow_add hx0,← mul_two]
      exact hlow
    simpa only [log_rpow hx0] using log_le_log (by positivity : 0 < X^d) hsize
  have hQ : (sharp f U q:ℝ) ≤ U := calc
    _ ≤ (q:ℝ)*B := by exact_mod_cast (hsharp ℓ hℓ U q hq).2
    _ ≤ arcCount ε C α*B := mul_le_mul_of_nonneg_right hqd (by positivity)
    _ = B*C*α^(-(2+ε)) := by unfold arcCount;ring
    _ ≤ _ := hqsharp α hl
  apply (hm ℓ q 2 a Y θ hℓ hle hq ha hy heq hqx (ht.trans hτ) (hlen.trans hlog)
    (Or.inr ⟨rfl,hQ⟩)).trans
  rw [mul_add]
  apply add_le_add le_rfl
  have he' := (herr ℓ q Y hℓ hlog).trans hl
  linarith [mul_le_mul_of_nonneg_right he' hx0.le]

end GroupIntersective
