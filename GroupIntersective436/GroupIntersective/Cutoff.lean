import GroupIntersective.Bump

/-! Equations (8.10)–(8.13). Fourier inversion on the finite sum.
For the tails, bound the integral of |ŵ| outside R by its first
absolute moment divided by R. -/
noncomputable section
open Real Polynomial Finset MeasureTheory GroupIntersective.Sieve
namespace GroupIntersective
variable {w : ℝ → ℝ}

theorem equation_8_10 (hw : SmoothWeight w) (f : ℤ[X]) (U X Y θ : ℝ) :
    phaseSum f U Y (-θ) (smoothD w f X) =
      ∫ ξ : ℝ, transform w ξ * phaseSum f U Y (-θ + ξ/X) (Dweight f) := by
  let G := fun n : ℤ => fun ξ : ℝ =>
    (Dweight f n:ℂ) * (transform w ξ * e (((f.eval n:ℤ):ℝ)/X * ξ)) *
      e (-θ * (f.eval n:ℤ))
  have hG (n : ℤ) : Integrable (G n) := by
    unfold G
    apply Integrable.mul_const
    apply Integrable.const_mul
    apply hw.integrable_transform.mono
    · exact (hw.continuous_transform.mul
        (continuous_e.comp (continuous_const.mul continuous_id'))).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul,e_norm,mul_one]
  have he (ξ : ℝ) : transform w ξ * phaseSum f U Y (-θ + ξ/X) (Dweight f) =
      ∑ n ∈ siftedBox f U Y, G n ξ := by
    rw [phaseSum,mul_sum]
    apply sum_congr rfl
    intro n _
    rw [show (-θ+ξ/X) * (f.eval n:ℤ) = ((f.eval n:ℤ):ℝ)/X*ξ + (-θ) * (f.eval n:ℤ)
      by ring,e_add]
    unfold G
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun n _ => hG n),phaseSum]
  apply sum_congr rfl
  intro n _
  unfold G smoothD
  rw [integral_mul_const,integral_const_mul,Complex.ofReal_mul,hw.inversion]

def firstMass (w : ℝ → ℝ) := 1 + ∫ ξ : ℝ, ‖transform w ξ‖
def firstMoment (w : ℝ → ℝ) := 1 + ∫ ξ : ℝ, |ξ| * ‖transform w ξ‖

theorem firstMass_pos (w : ℝ → ℝ) : 0 < firstMass w :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ => norm_nonneg _)

theorem firstMoment_pos (w : ℝ → ℝ) : 0 < firstMoment w :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))

theorem tail_extraction (hw : SmoothWeight w) (F : ℝ → ℂ) {M R X : ℝ}
    (_hM : 0 < M) (hR : 0 < R) (hX : 0 < X)
    (hb : ∀ ξ : ℝ, ‖F ξ‖ ≤ M*X)
    (hl : R * X ≤ ‖∫ ξ : ℝ, transform w ξ * F ξ‖) :
    ∃ ξ : ℝ, |ξ| ≤ 4*M*firstMoment w/R ∧ R * X / (4*firstMass w) ≤ ‖F ξ‖ := by
  have hA := firstMass_pos w
  have hB := firstMoment_pos w
  let a := R*X/(4*firstMass w)
  let b := R*X/(4*firstMoment w)
  have ha : 0 < a := by unfold a; positivity
  have hb' : 0 < b := by unfold b; positivity
  by_contra! hn
  have hF (ξ : ℝ) : ‖F ξ‖ ≤ a + b * |ξ| := by
    by_cases hc : |ξ| ≤ 4*M*firstMoment w/R
    · exact (hn ξ hc).le.trans (le_add_of_nonneg_right (by positivity))
    apply (hb ξ).trans
    apply le_add_of_nonneg_of_le ha.le
    have h := (div_lt_iff₀ hR).mp (not_le.mp hc)
    unfold b
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_right h hX]
  have hmaj := (hw.integrable_transform.norm.const_mul a).add (hw.integrable_moment.const_mul b)
  have ht := hl.trans (norm_integral_le_of_norm_le hmaj (Filter.Eventually.of_forall fun ξ => by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (hF ξ) (norm_nonneg _)).trans_eq
    simp only [Pi.add_apply]
    ring))
  simp only [Pi.add_apply] at ht
  rw [integral_add (hw.integrable_transform.norm.const_mul a)
    (hw.integrable_moment.const_mul b),integral_const_mul,integral_const_mul] at ht
  have hc : a * firstMass w + b * firstMoment w = R*X/2 := by
    unfold a b
    field_simp
    ring
  unfold firstMass firstMoment at hc
  linarith [mul_pos hR hX]

theorem equation_8_13 {h : ℤ[X]} (hi : IsIntersective h) (hs : PositiveShape h)
    (hk : 2 ≤ h.natDegree) (hw : SmoothWeight w)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {X Y U θ δ : ℝ} (hY : 2 ≤ Y) (hδ : 0 < δ)
    (he : evalR (auxiliary hi ℓ) Y = X)
    (hl : δ*X ≤ ‖weightHat w (auxiliary hi ℓ) U X Y θ‖) :
    let f := auxiliary hi ℓ
    let R := δ/(2*J f U)
    ∃ ξ : ℝ, |ξ| ≤ 4*(4*(h.natDegree:ℝ)^2)*firstMoment w/R ∧
      R * X / (4*firstMass w) ≤ ‖phaseSum f U Y (-θ + ξ/X) (Dweight f)‖ := by
  intro f R
  have hJ : 0 < J f U := J_pos (by unfold f; rwa [auxiliary_degree hi hℓ]) U
  have hR : 0 < R := by unfold R; positivity
  have hx : 0 < X := he ▸ (equation_4_4 hi hs hℓ (t:=Y) (by linarith)).1
  apply tail_extraction hw (fun ξ => phaseSum f U Y (-θ + ξ/X) (Dweight f))
    (by positivity) hR hx (fun _ => equation_8_12 hi hs hℓ hY he U _)
  rw [← equation_8_10 hw]
  unfold R
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [equation_8_9 hi hs hℓ he U θ w,norm_mul,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hJ,Complex.norm_real,Real.norm_eq_abs] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans_eq
    (mul_comm _ _))

end GroupIntersective
