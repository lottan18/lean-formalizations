import GroupIntersective.MajorDecay

/-! The partition scale in (9.1). The proof uses a fixed amount of
slack in the estimate Y = X^(1/k+o(1)) from Lemma 4.3. -/
noncomputable section
open Real Filter Polynomial GroupIntersective.Sieve
namespace GroupIntersective

def majorPower (k : ℕ) := 1/(8*(k:ℝ))

theorem majorPower_pos {k : ℕ} (hk : 2 ≤ k) : 0 < majorPower k := by
  have ht : 0 < k := by omega
  unfold majorPower
  positivity

theorem endpoint_lower {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {ε β : ℝ} (he : 0 < ε) (hβ : β*h.natDegree < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (Y : ℝ), 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      0 < Y → evalR (auxiliary hi ℓ) Y = X → X^β ≤ Y := by
  let k := h.natDegree
  have hmax := (bMax_slow h he).mul (Subpower.const (by positivity : 0 ≤ (2:ℝ)^k))
  filter_upwards [eventually_gt_atTop 0,endpoint_bounds hi hk hs he,
      hmax (1-β*k) (by exact sub_pos.mpr hβ)] with X hx hbound hm
  intro ℓ Y hℓ hle hy he
  obtain ⟨_,_,hl,_⟩ := hbound ℓ Y hℓ hle hy he
  rw [mul_pow,← mul_assoc] at hl
  apply le_of_pow_le_pow_left₀ (show k ≠ 0 by unfold k; omega) hy.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < X^(1-β*k))
  rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
  exact hl.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (b_le hi hk hℓ hle) (by positivity)).trans hm.2) (by positivity))

theorem partition_log {Y H R q Q B : ℝ} (hy : 2 ≤ Y) (_hH : 0 < H)
    (hR : 0 < R) (hq : 0 < q) (hQ : 0 < Q) (_hB : 0 < B)
    (hr : R*H = Y-1) (hle : Q ≤ q*B) (hsize : (2*B*R)^2*q ≤ Y) :
    log (Y/q)/2 ≤ log (H/Q) := by
  have hy0 : 0 < Y := by linarith
  have ht : Y/q ≤ (H/Q)^2 := by
    rw [div_pow,div_le_div_iff₀ hq (by positivity)]
    apply le_trans (b:=Y*(q*B)^2)
    · gcongr
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*R)^2)
    calc
      _ = (Y*q)*((2*B*R)^2*q) := by ring
      _ ≤ (Y*q)*Y := mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = Y^2*q := by ring
      _ ≤ (2*R*H)^2*q := by
        have : Y ≤ 2*R*H := by linarith
        gcongr
      _ = _ := by ring
  have hh := log_le_log (by positivity : 0 < Y/q) ht
  rw [log_pow,Nat.cast_ofNat] at hh
  linarith

theorem equation_9_1 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (ℓ q : ℕ) (Y U θ : ℝ), 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      0 < Y → evalR (auxiliary hi ℓ) Y = X →
      0 < q → (q:ℝ) < X^majorPower h.natDegree → |θ| ≤ X^(-1+majorPower h.natDegree) →
      let R := ⌈1+|θ| *X⌉₊
      let H := (Y-1)/R
      let Q := sharp (auxiliary hi ℓ) U q
      0 < H ∧ (R:ℝ)*H = Y-1 ∧ 1+|θ| *X ≤ R ∧ log (Y/q)/2 ≤ log (H/Q) := by
  obtain ⟨B,hB,hmajor⟩ := lemma_7_1 hi hk
  let δ := majorPower h.natDegree
  have hd := majorPower_pos hk
  have hd0 : 0 < δ := hd
  have hβ : (δ*6)*h.natDegree < 1 := by
    have hk0 : 0 < h.natDegree := by omega
    unfold δ majorPower
    field_simp
    norm_num
  filter_upwards [eventually_gt_atTop 1,endpoint_bounds hi hk hs he,endpoint_lower hi hk hs he hβ,
    (tendsto_rpow_atTop (show 0 < δ*3 by positivity)).eventually_ge_atTop ((6*B:ℝ)^2)]
    with X hx hyb hyl hb
  intro ℓ q Y U θ hℓ hle hy heq hq hqx hθ R H Q
  have hY := (hyb ℓ Y hℓ hle hy heq).1
  have hlow := hyl ℓ Y hℓ hle hy heq
  have hx0 : 0 < X := by linarith
  have hR : 1+|θ| *X ≤ R := Nat.le_ceil _
  have hr : 0 < (R:ℝ) := lt_of_lt_of_le (by positivity) hR
  have hH : 0 < H := div_pos (by linarith) hr
  have hRH : (R:ℝ)*H = Y-1 := mul_div_cancel₀ _ hr.ne'
  have hQ : 0 < Q := sharp_pos hq
  have hQb : (Q:ℝ) ≤ q*(B:ℝ) := by exact_mod_cast (hmajor ℓ hℓ U q hq).2
  refine ⟨hH,hRH,hR,partition_log hY hH hr (by positivity) (by positivity) (by positivity)
    hRH hQb ?_⟩
  have ht : |θ| *X ≤ X^δ := by
    apply (mul_le_mul_of_nonneg_right hθ hx0.le).trans_eq
    rw [← Real.rpow_add_one hx0.ne',show (-1:ℝ)+majorPower h.natDegree+1 = δ by unfold δ; ring]
  have hrb : (R:ℝ) ≤ 3*X^δ := by
    have hceil : (R:ℝ) < 1+|θ| *X + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_rpow hx.le hd0.le]
  calc
    _ ≤ (2*(B:ℝ)*(3*X^δ))^2*X^δ := by gcongr
    _ = (6*B:ℝ)^2*X^(δ*3) := by rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast hx0.le]; norm_num; ring
    _ ≤ X^(δ*3)*X^(δ*3) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = X^(δ*6) := by rw [← Real.rpow_add hx0]; congr 1; ring
    _ ≤ _ := hlow

end GroupIntersective
