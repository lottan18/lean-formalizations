import GroupIntersective.MajorFactors

/-! Combine the completed local factors, Lemma 7.4, and the decay in
Lemma 8.1. Choose η small enough for both of the exponents of Lemma 9.1. -/
noncomputable section
open Real Polynomial GroupIntersective.Sieve
namespace GroupIntersective

def qDecay (n : ℕ) (ε : ℝ) (q : ℕ) := (q:ℝ)^(-(1:ℝ)/((n:ℝ)+ε))
def bumpDecay (θ X : ℝ) := exp (-Real.sqrt (|θ| * X/2))

theorem complete_power {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (q Q n : ℕ) (U : ℝ), 0 < q → q ≤ Q →
      n = k ∨ (n = 2 ∧ (Q:ℝ) ≤ U) →
      (Q:ℝ)^η * (Q:ℝ)^completeExponent k η U Q / Q ≤ qDecay n ε q := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  let η := min ((1:ℝ)/k - 1/(k+ε)) (1/2 - 1/(2+ε)) / 2
  have h1 := one_div_lt_one_div_of_lt hk0 (show (k:ℝ) < k+ε by linarith)
  have h2 := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 2) (show (2:ℝ) < 2+ε by linarith)
  have hη : 0 < η := by
    unfold η
    exact div_pos (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)) (by norm_num)
  refine ⟨η,hη,?_⟩
  intro q Q n U hq hle hn
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast hq.trans_le hle
  have hQ0 : 0 < (Q:ℝ) := by linarith
  have hsmall : η + completeExponent k η U Q - 1 ≤ -(1:ℝ)/((n:ℝ)+ε) := by
    rw [neg_div]
    rcases hn with rfl|⟨rfl,h⟩
    · have hηk : 2*η ≤ (1:ℝ)/n - 1/(n+ε) := by
        unfold η
        rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
        exact min_le_left _ _
      have ht := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hk'
      unfold completeExponent
      split <;> linarith
    · have hη2 : 2*η ≤ (1:ℝ)/2 - 1/(2+ε) := by
        unfold η
        rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
        exact min_le_right _ _
      rw [completeExponent,if_pos h,Nat.cast_ofNat]
      linarith
  rw [← Real.rpow_add hQ0,← Real.rpow_sub_one hQ0.ne']
  refine (Real.rpow_le_rpow_of_exponent_le hQ hsmall).trans ?_
  rw [qDecay,neg_div,Real.rpow_neg hQ0.le,Real.rpow_neg (by positivity : 0 ≤ (q:ℝ))]
  simpa only [one_div] using (one_div_le_one_div_of_le (by positivity : 0 < (q:ℝ)^((1:ℝ)/(n+ε)))
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by positivity)))

theorem majorMain_le {w : ℝ → ℝ} {f : ℤ[X]} {Q : ℕ} {A : ℤ} {U X θ : ℝ}
    (hd : 2 ≤ f.natDegree) (hQ : 0 < Q) (hx : 0 < X) :
    ‖majorMain w f Q A U X θ‖ ≤ 2*X*‖transform w (θ*X)‖ *
      (J f U*mainFactor f U Q*‖completeSum f U A Q‖/Q) := by
  have hj := J_pos hd U
  have hp := (mainFactor_bounds hd U Q).1
  rw [majorMain,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hj,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity : 0 ≤ 2*J f U)).trans_eq
  rw [norm_mul,classMain,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx,abs_of_pos (by positivity)]
  ring

theorem majorMain_decay {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    {w : ℝ → ℝ} (hw : SmoothWeight w) (hB : Theorem_B_i hi) (hP : ExceptionalProduct hi)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ q n : ℕ) (a : ℤ) (U X θ : ℝ),
      0 < ℓ → 0 < q → IsCoprime a (q:ℤ) → 2 ≤ U → 0 < X →
      let f := auxiliary hi ℓ
      let Q := sharp f U q
      let A := (-a)*(correction f U q:ℤ)
      n = h.natDegree ∨ (n = 2 ∧ (Q:ℝ) ≤ U) →
      ‖majorMain w f Q A U X θ‖ ≤ C*(X*bumpDecay θ X*qDecay n ε q) := by
  obtain ⟨η,hη,hpow⟩ := complete_power hk he
  obtain ⟨B,hb,hlocal⟩ := local_major_bound hi hk hP hη
  obtain ⟨D,hd,hcomp⟩ := lemma_7_4 hi hk hB hη
  obtain ⟨M,hm,hdecay⟩ := hw.decay
  refine ⟨2*M*(B*D),by positivity,?_⟩
  intro ℓ q n a U X θ hℓ hq ha hu hx f Q A hn
  have hQ : 0 < Q := sharp_pos hq
  have hk' : 2 ≤ f.natDegree := by unfold f; rwa [auxiliary_degree hi hℓ]
  have hdec : ‖transform w (θ*X)‖ ≤ M*bumpDecay θ X := by
    simpa [bumpDecay,abs_mul,abs_of_pos hx] using hdecay (θ*X)
  have hc : ‖completeSum f U A Q‖ ≤ D*(Q:ℝ)^completeExponent h.natDegree η U Q :=
    hcomp ℓ U (-a) q hℓ hu hq ha.neg_left
  have hl := hlocal ℓ Q U hℓ hQ
  have hp := hpow q Q n U hq (Nat.le_of_dvd hQ (dvd_sharp _ _ _)) hn
  have hf := (mainFactor_bounds hk' U Q).1
  have hj := J_pos hk' U
  have hz : 0 < bumpDecay θ X := exp_pos _
  have hmul : J f U*mainFactor f U Q*‖completeSum f U A Q‖/Q ≤ B*D*qDecay n ε q := calc
    _ ≤ B*(Q:ℝ)^η*(D*(Q:ℝ)^completeExponent h.natDegree η U Q)/Q :=
      div_le_div_of_nonneg_right (mul_le_mul hl hc (norm_nonneg _) (by positivity)) (by positivity)
    _ = B*D*((Q:ℝ)^η * (Q:ℝ)^completeExponent h.natDegree η U Q / Q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  apply (majorMain_le hk' hQ hx).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hdec (by positivity : 0 ≤ 2*X)) hmul
    (by positivity) (by positivity)).trans_eq
  ring

end GroupIntersective
