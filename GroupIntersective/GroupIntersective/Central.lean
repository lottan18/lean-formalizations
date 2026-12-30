import GroupIntersective.BumpMass

/-! The central interval case (10.12)–(10.14). -/
noncomputable section
open Real Polynomial Finset Filter MeasureTheory GroupIntersective.Sieve
namespace GroupIntersective

def IntervalGain (A : Finset ℤ) (X c : ℝ) : Prop :=
  let α := density A X
  ∃ (x : ℤ) (n : ℕ), 0 < n ∧ Progression X x 1 n ∧ c*X/(loss α)^2 ≤ n ∧
    (1+c)*α ≤ density (pullback A x 1 n) n

theorem IntervalGain.weaken {A : Finset ℤ} {X c d : ℝ}
    (hx : 0 < X) (h : IntervalGain A X c) (hd : d ≤ c) : IntervalGain A X d := by
  obtain ⟨x,n,hn,hp,hl,ha⟩ := h
  refine ⟨x,n,hn,hp,(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hx.le)
    (sq_nonneg _)).trans hl,?_⟩
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hd)
    (show 0 ≤ density A X by unfold density; positivity)).trans ha

theorem indicatorHat_le (A : Finset ℤ) (ξ : ℝ) : ‖indicatorHat A ξ‖ ≤ A.card := by
  unfold indicatorHat fourierSum
  apply (norm_sum_le _ _).trans
  simp [e_norm]

theorem equation_10_14 {A : Finset ℤ} {X τ η : ℝ} {g : ℝ → ℂ} (hg : Continuous g)
    (hx : 0 < X) (hA : A ⊆ box X) (ha : 0 < density A X) (_hη : 0 < η)
    (hlarge : density A X^2*X^2/1024 ≤
      ‖∫ ξ in Set.Icc (-τ) τ, trilinear A X g ξ‖)
    (hint : η*(∫ ξ in Set.Icc (-τ) τ, ‖g ξ‖) < 1/1024) :
    ∃ ξ : ℝ, |ξ| ≤ τ ∧ η*density A X*X ≤ ‖balancedHat A X ξ‖ := by
  let α := density A X
  let m := α*X
  have hm : 0 < m := mul_pos ha hx
  have he : (A.card:ℝ) = m := (div_mul_cancel₀ _ hx.ne').symm
  by_contra! hn
  have hi : IntegrableOn (fun ξ => m*(η*m)*‖g ξ‖) (Set.Icc (-τ) τ) :=
    (continuous_const.mul hg.norm).integrableOn_Icc
  have ht : density A X^2*X^2/1024 ≤ ∫ ξ in Set.Icc (-τ) τ, m*(η*m)*‖g ξ‖ := by
    apply hlarge.trans
    apply norm_integral_le_of_norm_le hi
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards with ξ hξ
    rw [trilinear,norm_mul,norm_mul,balancedHat_neg _ hA,Complex.norm_conj]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul ((indicatorHat_le A ξ).trans_eq he)
      ((hn ξ (abs_le.mpr hξ)).le.trans_eq (mul_assoc _ _ _)) (norm_nonneg _) hm.le
  rw [integral_const_mul] at ht
  have h := mul_lt_mul_of_pos_left hint (pow_pos hm 2)
  unfold m at h
  rw [mul_pow] at h
  unfold m α at ht
  unfold α at h
  linarith

theorem central_gain {h : ℤ[X]} (hi : IsIntersective h) (hp : Lemma_5_4)
    {C K : ℝ} (hc : 1 ≤ C) (hk : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Finset ℤ) (X : ℝ) (g : ℝ → ℂ),
      1 ≤ X → A ⊆ box X → Continuous g →
      let α := density A X
      let τ := arcRadius C α X
      0 < α → α ≤ 2/3 →
      (∀ ξ : ℝ, |ξ| ≤ τ → ‖g ξ‖ ≤ K*(X*bumpDecay ξ X) + α*X/4096) →
      α^2*X^2/1024 ≤ ‖∫ ξ in Set.Icc (-τ) τ, trilinear A X g ξ‖ →
      IntervalGain A X c := by
  obtain ⟨D,hD,hprog⟩ := hp
  have hc0 : 0 < C := by linarith
  have hE := envelopeMass_pos
  let B := K*envelopeMass+C
  have hb : 1 ≤ B := hc.trans (le_add_of_nonneg_left (by positivity))
  have hb0 : 0 < B := by linarith
  let η := (1/2048)/B
  have heta : 0 < η := by unfold η; positivity
  have heta' : η < 1 := (div_lt_one hb0).mpr (by linarith)
  let L := log (3/2)
  have hl : 0 < L := log_pos (by norm_num)
  let R := C+1/L^2
  have hr : 0 < R := by unfold R; positivity
  refine ⟨min (D*η/R) (η/20),by positivity,?_⟩
  intro A X g hx hA hg α τ ha hu hbound hlarge
  have hx0 : 0 < X := by linarith
  have hint : (∫ ξ in Set.Icc (-τ) τ, ‖g ξ‖) ≤ B :=
    central_integral hx0 ha hu hc0 hk hbound
  have hsmall : η*(∫ ξ in Set.Icc (-τ) τ, ‖g ξ‖) < 1/1024 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hint heta.le)
      (by unfold η; rw [div_mul_cancel₀ _ hb0.ne']; norm_num)
  obtain ⟨ξ,hξ,hf⟩ := equation_10_14 hg hx0 hA ha heta hlarge hsmall
  obtain ⟨x,n,hn,hP,hsize,hd⟩ := hprog h hi X A η 1 ξ hx hA heta heta' one_pos
    (Or.inl ⟨0,by simpa only [balancedHat,Int.cast_zero,zero_div,zero_add] using hf⟩)
  rw [scale_one] at hP hsize hd
  rw [Nat.cast_one,one_mul] at hsize
  have hL := loss_lower ha hu
  have hl' : 0 < loss α := hl.trans_le hL
  have ht : max 1 (|ξ| * X) ≤ R*(loss α)^2 := by
    unfold R
    rw [add_mul]
    apply max_le
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [one_div,le_inv_mul_iff₀ (by positivity),mul_one]
      exact pow_le_pow_left₀ hl.le hL _
    · exact ((le_div_iff₀ hx0).mp hξ).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨x,n,hn,hP,?_,?_⟩
  · apply le_trans _ hsize
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hx0.le) (sq_nonneg _))
    rw [div_mul_eq_mul_div,div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) ht
  · exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl (min_le_right _ _)) ha.le).trans hd

end GroupIntersective
