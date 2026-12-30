import GroupIntersective.LargeFrequency

/-! Equations (11.5)–(11.7), including the scale λ(q) and absorption
of fixed constants into the final exponent. -/
noncomputable section
open Real Finset Polynomial Filter
namespace GroupIntersective

theorem loss_square {α : ℝ} (ha : 0 < α) (hu : α ≤ 2/3) : (loss α)^2 ≤ 1/α^2 := by
  have hl := (log_pos (show (1:ℝ) < 3/2 by norm_num)).trans_le (loss_lower ha hu)
  have hl' : loss α ≤ 1/α := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  simpa only [div_pow,one_pow] using pow_le_pow_left₀ hl.le hl' 2

def classicalPower (k : ℕ) (ε : ℝ) := (k:ℝ)*(2+ε)+4+ε

theorem equation_11_7 {h : ℤ[X]} (hi : IsIntersective h) {q : ℕ}
    {ε α ξ X C E c : ℝ} (hx : 0 < X) (ha : 0 < α) (hu : α ≤ 2/3)
    (hc : 0 < c) (hC : 1 ≤ C) (hE : 0 < E)
    (hq : 0 < q) (hqd : (q:ℝ) ≤ arcCount ε C α) (hξ : |ξ| ≤ arcRadius C α X) :
    c*E/(C^h.natDegree*C)*α^(classicalPower h.natDegree ε)*X ≤
      c*(E*α^(2+ε))*X / ((scale hi q:ℝ) * max 1 (|ξ| * X)) := by
  let k := h.natDegree
  have hC0 : 0 < C := by linarith
  have hscale : (scale hi q:ℝ) ≤ (arcCount ε C α)^k :=
    le_trans (by exact_mod_cast scale_upper hi hq : (scale hi q:ℝ) ≤ (q:ℝ)^k)
      (pow_le_pow_left₀ (by positivity) hqd _)
  have ht : max 1 (|ξ| * X) ≤ C/α^2 := by
    apply max_le
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
    · exact ((le_div_iff₀ hx).mp hξ).trans
        ((mul_le_mul_of_nonneg_left (loss_square ha hu) hC0.le).trans_eq (by ring))
  have hs : 0 < (scale hi q:ℝ) := by exact_mod_cast scale_pos hi q
  have ht0 : 0 < max 1 (|ξ| * X) := one_pos.trans_le (le_max_left _ _)
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity)
    (mul_pos hs ht0) (mul_le_mul hscale ht ht0.le (hs.le.trans hscale)))
  have he : classicalPower h.natDegree ε = (2+ε)*(k:ℝ)+(2+ε)+2 := by
    unfold classicalPower k; ring
  rw [he,arcCount,Real.rpow_neg ha.le,Real.rpow_add ha,Real.rpow_add ha,
    Real.rpow_mul_natCast ha.le,Real.rpow_two,mul_pow,inv_pow]
  unfold k
  exact le_of_eq (by field_simp)

theorem classical_progression {h : ℤ[X]} (hi : IsIntersective h)
    (hp : Lemma_5_4) {ε C c : ℝ} (he : 0 < ε) (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℝ in atTop, ∀ A : Finset ℤ, A ⊆ box X →
      let α := density A X
      exp (-F ε X) ≤ α → α ≤ 2/3 →
      ((∃ ξ : ℝ, |ξ| ≤ arcRadius C α X ∧ c*α^2*X^2 ≤ frequencyMass ε (arcCount ε C α) A ξ)
        ∨ IntervalGain A X c) →
      ∃ (q n : ℕ) (x : ℤ), 0 < q ∧ 0 < n ∧ Progression X x (scale hi q) n ∧
        b*α^(classicalPower h.natDegree ε)*X ≤ n ∧
        α+b*α^(3+ε) ≤ density (pullback A x (scale hi q) n) n := by
  obtain ⟨d,hd,hp'⟩ := hp
  obtain ⟨E,hE,hE',hbal⟩ := equation_11_4 he hC hc
  have hC0 : 0 < C := by linarith
  let b := min c (min (E/20) (d*E/(C^h.natDegree*C)))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ c := min_le_left _ _
  have hbE : b ≤ E/20 := (min_le_right _ _).trans (min_le_left _ _)
  have hbD : b ≤ d*E/(C^h.natDegree*C) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b,hb,?_⟩
  filter_upwards [eventually_gt_atTop 1,hbal] with X hx hf
  intro A hA α hl hu hor
  have hx0 : 0 < X := by linarith
  have ha := (exp_pos _).trans_le hl
  have ha' : α ≤ 1 := by linarith
  have hα : α^(3+ε) = α^(2+ε)*α := by
    rw [show (3:ℝ)+ε = (2+ε)+1 by ring,Real.rpow_add ha,Real.rpow_one]
  have hα' := Real.rpow_le_one ha.le ha' (show 0 ≤ 2+ε by positivity)
  rcases hor with ⟨ξ,hξ,hm⟩|hg
  · obtain ⟨⟨q,a⟩,hp,hbig⟩ := hf A ξ hA hl hu hξ hm
    obtain ⟨hq,hqd,_⟩ := mem_fractions.mp hp
    have hq0 : 0 < q := by omega
    have heta : E*α^(2+ε) < 1 := (mul_le_of_le_one_right hE.le hα').trans_lt hE'
    obtain ⟨x,n,hn,hP,hs,hd'⟩ := hp' h hi X A (E*α^(2+ε)) q ξ hx.le hA
      (by positivity) heta hq0 (Or.inl ⟨a,by simpa only [point,balancedHat,Int.cast_natCast] using hbig⟩)
    refine ⟨q,n,x,hq0,hn,hP,?_,?_⟩
    · exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbD (by positivity)) hx0.le)
        ((equation_11_7 hi hx0 ha hu hd hC hE hq0 hqd hξ).trans hs)
    · apply le_trans _ hd'
      rw [hα]
      linarith only [mul_le_mul_of_nonneg_right hbE (show 0 ≤ α^(2+ε)*α by positivity)]
  · obtain ⟨x,n,hn,hP,hsize,hg'⟩ := hg
    refine ⟨1,n,x,one_pos,hn,by rwa [scale_one],?_,?_⟩
    · refine le_trans ?_ hsize
      have hl0 := (log_pos (show (1:ℝ)<3/2 by norm_num)).trans_le (loss_lower ha hu)
      have hpow : α^(classicalPower h.natDegree ε) ≤ α^2 := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge ha ha'
          (by unfold classicalPower; linarith [show 0 ≤ (h.natDegree:ℝ)*(2+ε) by positivity])
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hb' hpow (by positivity) hc.le) hx0.le)
      exact le_trans (le_of_eq (by field_simp; rfl))
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (loss_square ha hu))
    · rw [scale_one]
      apply le_trans _ hg'
      rw [hα]
      linarith only [mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right hb.le hα').trans hb') ha.le]

theorem absorb_power {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ α : ℝ, 0 < α → α ≤ 2/3 → α^R ≤ b*α^t := by
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(2:ℝ)/3)
    (by norm_num) (by norm_num)).eventually_le_const hb).exists
  filter_upwards [eventually_ge_atTop (t+n)] with R hR
  intro α ha hu
  apply le_trans (Real.rpow_le_rpow_of_exponent_ge ha (by linarith) hR)
  rw [Real.rpow_add_natCast ha.ne',mul_comm]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ ha.le hu _).trans hn) (by positivity)

end GroupIntersective
