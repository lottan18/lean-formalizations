import GroupIntersective.Middle

/-! Equation (10.9). Use Proposition 7.2 at q=1 and estimate the
resulting error uniformly over all allowed moduli. -/
noncomputable section
open Real Polynomial Finset Filter GroupIntersective.Sieve
open scoped Classical
namespace GroupIntersective

theorem sieve_one {f : ℤ[X]} (hd : 2 ≤ f.natDegree) (U : ℝ) :
    Complete f U 1 ∧ Wq f U 1 0 ∧ allowed f U 1 0 = W f U ∧
      J f U * mainFactor f U 1 = 1 := by
  have hn : ∀ p ∈ smallPrimes U, ¬p ∣ 1 :=
    fun _ hp => (mem_smallPrimes.mp hp).1.not_dvd_one
  have hh : ∀ p ∈ smallPrimes U, ¬p^gamma f p ∣ 1 :=
    fun p hp h => hn p hp ((dvd_pow_self p (gamma_pos f p).ne').trans h)
  refine ⟨fun p hp h => (hn p hp h).elim,fun p hp h => (hh p hp h).elim,?_,?_⟩
  · ext n
    simp [allowed,Int.modEq_iff_dvd]
  · have he : completePrimes f U 1 = ∅ := by
      ext p
      simp only [completePrimes,mem_filter,notMem_empty,iff_false]
      exact fun h => hh p h.1 h.2
    rw [J_times_mainFactor hd,he,prod_empty]

theorem weighted_one {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) (hA : FundamentalLemma) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ℓ : ℕ) (Y u v U : ℝ), 0 < ℓ → 1 ≤ u → u < v → v ≤ Y →
      3 ≤ U → sieveC*log U*log (log U) ≤ log (v-u) →
      let f := auxiliary hi ℓ
      |J f U * weightedCount f (W f U) u v - (evalR f v - evalR f u)| ≤
        K*J f U*arcError U (v-u)*evalR f Y := by
  obtain ⟨K,hK,hbound⟩ := proposition_7_2_endpoint hi hs hk hA
  refine ⟨K,hK,?_⟩
  intro ℓ Y u v U hℓ hu hv hY hU hl f
  have hd : 2 ≤ f.natDegree := by unfold f; rwa [auxiliary_degree hi hℓ]
  have hJ := J_pos hd U
  have hy : 0 < Y := by linarith
  have hx : 0 < evalR f Y := (equation_4_4 hi hs hℓ (by linarith : 1 ≤ Y)).1
  obtain ⟨hc,hw,hp,hj⟩ := sieve_one hd U
  have hb := hbound ℓ hℓ U 1 0 u v (v-u) Y hU one_pos hu (by linarith)
    (by simpa using hl) hc hw hv.le (by linarith) (by linarith)
  change |weightedCount f (allowed f U 1 0) u v -
    (evalR f v - evalR f u)/(↑(1:ℕ):ℝ)*mainFactor f U 1| ≤
      K*sieveError U ((v-u)/(↑(1:ℕ):ℝ))*(evalR f Y/Y) at hb
  rw [hp,Nat.cast_one,div_one,div_one] at hb
  have hh := mul_le_mul_of_nonneg_left hb hJ.le
  rw [← abs_of_pos hJ,← abs_mul,abs_of_pos hJ,mul_sub,mul_left_comm (J f U) _ (mainFactor f U 1),
    hj,mul_one] at hh
  apply hh.trans
  have he : 0 < arcError U (v-u) := exp_pos _
  calc
    _ = K*J f U*arcError U (v-u)*evalR f Y*((v-u)/Y) := by
      unfold sieveError arcError
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hy).mpr (by linarith))

theorem middle_error {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    {ε K η : ℝ} (he : 0 < ε) (hK : 0 < K) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (H : ℝ), 0 < ℓ → majorPower h.natDegree * log X ≤ log H →
      let U := sieveCutoff X
      K*J (auxiliary hi ℓ) U*arcError U H ≤ η := by
  obtain ⟨B,hB,hj⟩ := J_le hi hk
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,F_large he,
    sieve_error_small (majorPower_pos hk) he (by positivity : 0 < K*B/η) (h.natDegree-1)]
    with X hlog hf herr
  intro ℓ H hℓ hl U
  have he' : 0 < arcError U H := exp_pos _
  have ht := (herr H hl).trans (exp_le_one_iff.mpr (by linarith [hf.1]))
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hj ℓ hℓ X hlog) hK.le) he'.le)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hη,one_mul,mul_assoc K] at ht
  have hlog' : 0 < log X := by linarith
  have hH : 0 < log H := (mul_pos (majorPower_pos hk) hlog').trans_le hl
  have hu : 0 < log U := by unfold U; rw [sieveCutoff,log_exp]; positivity
  apply le_trans _ ht
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by linarith) hu.le)) (by positivity)

theorem equation_10_9 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) (hA : FundamentalLemma) {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (Y u v : ℝ), 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      1 ≤ u → u < v → v ≤ Y →
      let f := auxiliary hi ℓ
      let U := sieveCutoff X
      evalR f Y = X → evalR f u = X/4 → evalR f v = 3*X/4 →
      |J f U * weightedCount f (W f U) u v - X/2| ≤ η*X := by
  obtain ⟨K,hK,hbound⟩ := weighted_one hi hk hs hA
  obtain ⟨c,_,hmiddle⟩ := middle_length hi hk hs he
  filter_upwards [eventually_gt_atTop 0,large_cutoff,sieve_length (majorPower_pos hk),
    hmiddle,middle_error hi hk he hK hη] with X hx hu hlen hm herr
  intro ℓ Y u v hℓ hle h1 huv hv f U hY hu' hv'
  have hl := (hm ℓ Y u v hℓ hle (by linarith) (by linarith) (by linarith) hY hu' hv').2
  have hl' : sieveC*log U*log (log U) ≤ log (v-u) := by
    have h : 1 < log U := log_three_gt.trans_le (log_le_log (by norm_num) hu)
    have hpos : 0 ≤ sieveC*log U*log (log U) := mul_nonneg
      (mul_nonneg sieveC_pos.le (by linarith)) (log_pos h).le
    have ht : 2*sieveC*log U*log (log U) ≤ log (v-u) := hlen.trans hl
    linarith
  have hh := hbound ℓ Y u v U hℓ h1 huv hv hu hl'
  dsimp only at hh
  rw [hY,hu',hv',show 3*X/4-X/4 = X/2 by ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (herr ℓ (v-u) hℓ hl) hx.le)

end GroupIntersective
