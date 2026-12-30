import GroupIntersective.MajorIntegral

/-! Residue classes and the n=1 term in (9.7). -/
noncomputable section
open Real Polynomial Finset GroupIntersective.Sieve
open scoped Classical
namespace GroupIntersective

theorem auxiliary_derivative_one {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    |Dweight (auxiliary hi ℓ) 1| ≤ (h.natDegree:ℝ)^2*(coefficientConstant h:ℝ)*
      (ℓ:ℝ)^(h.natDegree-1) := by
  let f := auxiliary hi ℓ
  let k := h.natDegree
  have he : f.derivative.natDegree+1 = k := by
    unfold f k
    rw [natDegree_derivative,auxiliary_degree hi hℓ,Nat.sub_add_cancel (by omega)]
  have hu : |f.derivative.eval 1| ≤ (k:ℤ)^2*coefficientConstant h*(ℓ:ℤ)^(k-1) := by
    rw [eval_eq_sum_range,he]
    simp only [one_pow,mul_one]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _ ∈ range k, coefficientConstant h*(ℓ:ℤ)^(k-1)*k)
    · apply sum_le_sum
      intro i hi'
      rw [coeff_derivative,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i:ℤ)+1)]
      have hc := coefficientConstant_nonneg h
      exact mul_le_mul (remark_4_2 hi (by omega) hℓ (i+1))
        (by exact_mod_cast mem_range.mp hi') (by positivity) (by positivity)
    · rw [sum_const,card_range,nsmul_eq_mul]
      exact le_of_eq (by ring)
  unfold Dweight
  rw [evalR_int]
  unfold f k at hu
  exact_mod_cast hu

theorem class_phase (w : ℝ → ℝ) (f : ℤ[X]) (X θ : ℝ)
    (A : ℤ) {Q : ℕ} (hQ : 0 < Q) {n b : ℤ} (hn : n ≡ b [ZMOD (Q:ℤ)]) :
    (smoothD w f X n:ℂ)*e ((A/(Q:ℝ)-θ)*(f.eval n:ℤ)) =
      character Q (A*f.eval b) * ((Dweight f n:ℂ)*smoothFactor w f X θ n) := by
  rw [← character_congr hQ ((eval_congr f hn).mul_left A),character,smoothD,
    Complex.ofReal_mul,Int.cast_mul,smoothFactor,evalR_int,
    show (A/(Q:ℝ)-θ)*(f.eval n:ℤ) =
      (A:ℝ)*(f.eval n:ℤ)/Q + -θ*(f.eval n:ℤ) by ring,e_add]
  ring

theorem split_classes (w : ℝ → ℝ) (f : ℤ[X]) (U X Y θ : ℝ)
    (A : ℤ) {Q : ℕ} [NeZero Q] (hY : 1 ≤ Y) :
    let G := smoothFactor w f X θ
    let P := fun n => (smoothD w f X n:ℂ)*e ((A/(Q:ℝ)-θ)*(f.eval n:ℤ))
    phaseSum f U Y (A/(Q:ℝ)-θ) (smoothD w f X) =
      (if W f U 1 then P 1 else 0) +
        ∑ s : ZMod Q, residueTerm f U A Q s * classSum f (allowed f U Q s.val) G 1 Y := by
  intro G P
  let S := (spanI 1 Y).filter (W f U)
  have hsplit : phaseSum f U Y (A/(Q:ℝ)-θ) (smoothD w f X) =
      (if W f U 1 then P 1 else 0) + ∑ n ∈ S, P n := by
    have hbox : box Y = insert 1 (spanI 1 Y) := by
      have h1 : (1:ℤ) ≤ ⌊Y⌋ := Int.le_floor.mpr (by simpa)
      ext n
      simp only [box,mem_Icc,mem_insert,spanI,Int.floor_one,mem_Ioc]
      omega
    have hn : 1 ∉ spanI 1 Y := by simp [spanI]
    change (∑ n ∈ (box Y).filter (W f U), P n) = _
    rw [hbox,sum_filter,sum_insert hn,← sum_filter]
  rw [hsplit,← sum_fiberwise S (fun n : ℤ => (n:ZMod Q)) P]
  congr 1
  apply sum_congr rfl
  intro s _
  have hs : S.filter (fun n : ℤ => (n:ZMod Q) = s) =
      (spanI 1 Y).filter (allowed f U Q s.val) := by
    ext n
    simp only [S,mem_filter,allowed,← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,
      ZMod.natCast_zmod_val,and_assoc]
  rw [hs,classSum,mul_sum]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hw,hc⟩ := (mem_filter.mp hn).2
  rw [residueTerm,if_pos ((Wq_congr hc).mp (W_to_Wq hw))]
  exact class_phase w f X θ A (NeZero.pos _) hc

theorem split_error {w : ℝ → ℝ} (hw : SmoothWeight w) (f : ℤ[X]) (U X Y θ : ℝ)
    (A : ℤ) {Q : ℕ} (hQ : 0 < Q) (hY : 1 ≤ Y) {M : ℂ} {E : ℝ} (hE : 0 ≤ E)
    (hclass : ∀ b : ℤ, Wq f U Q b →
      ‖classSum f (allowed f U Q b) (smoothFactor w f X θ) 1 Y - M‖ ≤ E/Q) :
    ‖phaseSum f U Y (A/(Q:ℝ)-θ) (smoothD w f X) - M*completeSum f U A Q‖ ≤
      |Dweight f 1| + E := by
  let : NeZero Q := ⟨hQ.ne'⟩
  rw [split_classes w f U X Y θ A hY,completeSum_eq,mul_comm M,sum_mul,
    add_sub_assoc,← sum_sub_distrib]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · split
    · rw [norm_mul,e_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
        smoothD,abs_mul,abs_of_nonneg (hw.range _).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hw.range _).2
    · rw [norm_zero]
      exact abs_nonneg _
  · apply (norm_sum_le _ _).trans
    apply le_trans (b:=∑ _ : ZMod Q, E/Q)
    · apply sum_le_sum
      intro s _
      rw [← mul_sub,norm_mul,residueTerm]
      split
      · rw [character,e_norm,one_mul]
        exact hclass _ (by assumption)
      · rw [norm_zero,zero_mul]
        positivity
    · rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

end GroupIntersective
