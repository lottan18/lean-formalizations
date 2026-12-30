import GroupIntersective.MajorVariation

/-! Short intervals and equation (9.5). -/
noncomputable section
open Real Polynomial Finset MeasureTheory GroupIntersective.Sieve
open scoped Classical
namespace GroupIntersective

theorem classSum_append (f : ℤ[X]) (P : ℤ → Prop) (G : ℝ → ℂ)
    {v u t : ℝ} (hv : v ≤ u) (ht : u ≤ t) :
    classSum f P G v t = classSum f P G v u + classSum f P G u t := by
  have he : spanI v t = spanI v u ∪ spanI u t := by
    ext n
    simp only [mem_union,mem_spanI]
    constructor
    · rintro ⟨hn,hn'⟩
      exact (le_or_gt (n:ℝ) u).imp (fun h => ⟨hn,h⟩) (fun h => ⟨h,hn'⟩)
    · rintro (⟨hn,hn'⟩|⟨hn,hn'⟩)
      · exact ⟨hn,hn'.trans ht⟩
      · exact ⟨hv.trans_lt hn,hn'⟩
  unfold classSum
  rw [he,filter_union,sum_union]
  exact disjoint_left.mpr fun _ hn hm =>
    (mem_spanI.mp (mem_filter.mp hm).1).1.not_ge (mem_spanI.mp (mem_filter.mp hn).1).2

theorem mainIntegral_append (f : ℤ[X]) {G : ℝ → ℂ} (hc : Continuous G)
    {v u t : ℝ} (hv : v ≤ u) (ht : u ≤ t) :
    mainIntegral f G v t = mainIntegral f G v u + mainIntegral f G u t := by
  have hf : Continuous (fun x => (evalR f.derivative x:ℂ)*G x) :=
    (Complex.continuous_ofReal.comp (continuous_evalR _)).mul hc
  unfold mainIntegral
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (hv.trans ht),
    ← intervalIntegral.integral_of_le hv,← intervalIntegral.integral_of_le ht]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable v u) (hf.intervalIntegrable u t)).symm

theorem sum_short_intervals (f : ℤ[X]) (P : ℤ → Prop) {G : ℝ → ℂ} (hc : Continuous G)
    {H B : ℝ} {C : ℂ} (hH : 0 < H) (R : ℕ)
    (hbound : ∀ v : ℝ, 1 ≤ v → v+H ≤ 1+R*H →
      ‖classSum f P G v (v+H) - C*mainIntegral f G v (v+H)‖ ≤ B) :
    ‖classSum f P G 1 (1+R*H) - C*mainIntegral f G 1 (1+R*H)‖ ≤ R*B := by
  induction R with
  | zero => simp [classSum,mainIntegral,spanI]
  | succ R ih =>
    let v := 1+R*H
    have hv : 1 ≤ v := le_add_of_nonneg_right (by positivity)
    have ht : v ≤ v+H := by linarith
    have he : 1+(↑(R+1):ℝ)*H = v+H := by unfold v; push_cast; ring
    rw [he] at hbound ⊢
    have hprev := ih (fun t hl hu => hbound t hl (hu.trans ht))
    rw [classSum_append f P G hv ht,mainIntegral_append f hc hv ht,mul_add,add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add hprev (hbound v hv le_rfl)).trans_eq
      (by push_cast; ring))

def arcError (U H : ℝ) := exp (-(1/4) * log H / log U)

theorem equation_9_5 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w) (hA : FundamentalLemma) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ℓ Q R : ℕ) (X Y H U θ : ℝ) (b : ℤ), 0 < ℓ →
      0 < Q → 2 ≤ Y → 0 < H → (R:ℝ)*H = Y-1 → 1+|θ| *X ≤ R → 3 ≤ U →
      sieveC * log U * log (log U) ≤ log (H/Q) →
      let f := auxiliary hi ℓ
      let G := smoothFactor w f X θ
      evalR f Y = X → Complete f U Q → Wq f U Q b →
      ‖classSum f (allowed f U Q b) G 1 Y -
        ((mainFactor f U Q / Q:ℝ):ℂ)*mainIntegral f G 1 Y‖ ≤
        K*(X/Q)*arcError U (H/Q) := by
  obtain ⟨A,ha,hcount⟩ := proposition_7_2_endpoint hi hs hk hA
  obtain ⟨B,hb,hvar⟩ := equation_9_4 hw hi hs
  refine ⟨A*B,by positivity,?_⟩
  intro ℓ Q R X Y H U θ b hℓ hQ hY hH hRH hR hU hl f G he hc hgood
  have hx : 0 < X := he ▸ (equation_4_4 hi hs hℓ (t:=Y) (by linarith)).1
  have hy : 0 < Y := by linarith
  have hq : 0 < (Q:ℝ) := by positivity
  have hRY : 1+R*H = Y := by linarith
  let D := A*sieveError U (H/Q)*(X/Y)
  have hd : 0 < D := by unfold D sieveError; positivity
  have ht (v : ℝ) (hv : 1 ≤ v) (ht : v+H ≤ 1+R*H) :
      ‖classSum f (allowed f U Q b) G v (v+H) -
        ((mainFactor f U Q/Q:ℝ):ℂ)*mainIntegral f G v (v+H)‖ ≤ D*B := by
    rw [hRY] at ht
    refine le_trans (weighted_parts (hasDerivAt_smoothFactor hw f X θ)
      (continuous_smoothPrime hw f X θ) f _ (by linarith : v ≤ v+H) (B:=D) ?_)
        (mul_le_mul_of_nonneg_left (hvar ℓ X Y R H v θ hℓ hY hH hRH hR hv ht he) hd.le)
    intro t htt
    have hz := hcount ℓ hℓ U Q b v t H Y hU hQ hv hH hl hc hgood htt.1 htt.2 ht
    dsimp only at hz
    unfold D
    rw [← he,show mainFactor f U Q/Q*(evalR f t - evalR f v) =
      (evalR f t - evalR f v)/Q*mainFactor f U Q by ring]
    exact hz
  have hsum := sum_short_intervals f _ (continuous_smoothFactor hw f X θ) hH R ht
  rw [hRY] at hsum
  apply hsum.trans
  have herr : 0 < arcError U (H/Q) := exp_pos _
  calc
    _ = A*B*(X/Q)*arcError U (H/Q)*(R*H/Y) := by
      unfold D sieveError arcError
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hy).mpr (by linarith))

end GroupIntersective
