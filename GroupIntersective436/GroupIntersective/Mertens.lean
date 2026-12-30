import GroupIntersective.EulerBounds

/-! Two-sided bounds of Mertens type for the prime products. -/
noncomputable section
open Real Finset
namespace GroupIntersective

theorem inv_prime_le_half {p : ℕ} (hp : p.Prime) : (p:ℝ)⁻¹ ≤ 1/2 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

private theorem compare_factor {p : ℕ} (hp : p.Prime) {δ : ℝ} (hδ : 0 < δ) :
    (1 - (p:ℝ)⁻¹)⁻¹ ≤ exp (2 * δ * (log p / p)) * (1 - (p:ℝ)^(-1-δ))⁻¹ := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have h1 := inv_prime_le_half hp
  have hlog := log_pos hp1
  have hpow : (p:ℝ)^(-1-δ) = (p:ℝ)⁻¹ * exp (-(δ * log p)) := by
    rw [sub_eq_add_neg,Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]
    ring_nf
  have hpos : 0 < 1 - (p:ℝ)^(-1-δ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by linarith) hpos,one_mul]
  have h2 := Real.add_one_le_exp (-(δ*log p))
  have h3 := Real.add_one_le_exp (2*δ*(log p/p))
  rw [hpow]
  apply le_trans _ (mul_le_mul_of_nonneg_right h3 (by linarith))
  rw [div_eq_mul_inv]
  have hx := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hp0.le)
  have hy := mul_le_mul_of_nonneg_left h1
    (show (0:ℝ) ≤ 2*δ*log p*(p:ℝ)⁻¹ by positivity)
  nlinarith

def mertensConstant := exp 4 * (1 + (log 2)⁻¹)

theorem mertensConstant_pos : 0 < mertensConstant := by
  have h := log_pos (show (1:ℝ) < 2 by norm_num)
  unfold mertensConstant
  positivity

theorem mertens_upper {U : ℝ} (hU : 2 ≤ U) :
    ∏ p ∈ smallPrimes U, (1 - (p:ℝ)⁻¹)⁻¹ ≤ mertensConstant * log U := by
  have hlog := log_pos (show 1 < U by linarith)
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  let δ := (log U)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hb : 2 * δ * (∑ p ∈ smallPrimes U, log (p:ℝ) / p) ≤ 4 := by
    refine (mul_le_mul_of_nonneg_left (weighted_prime_sum hU) (by positivity : 0 ≤ 2*δ)).trans_eq ?_
    unfold δ
    field_simp
    norm_num
  calc
    _ ≤ ∏ p ∈ smallPrimes U, (exp (2*δ*(log p/p)) * (1 - (p:ℝ)^(-1-δ))⁻¹) := by
      apply prod_le_prod₀
      · intro p hp
        exact inv_nonneg.mpr (by linarith [inv_prime_le_half (mem_smallPrimes.mp hp).1])
      · intro p hp
        exact compare_factor (mem_smallPrimes.mp hp).1 hδ
    _ ≤ exp 4 * (1 + 1/δ) := by
      rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
      apply mul_le_mul (Real.exp_le_exp.mpr hb) (euler_shifted U hδ) _ (exp_pos _).le
      apply prod_nonneg
      intro p hp
      exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast (mem_smallPrimes.mp hp).1.one_lt) (by linarith)).le)
    _ ≤ _ := by
      rw [mertensConstant,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      have h1 : 1 ≤ (log 2)⁻¹ * log U :=
        (one_le_inv_mul₀ h2).mpr (log_le_log (by norm_num) hU)
      simp only [δ,one_div,inv_inv]
      linarith

theorem mertens_lower {w : ℝ} (hw : 2 ≤ w) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p : ℕ, p.Prime → (p:ℝ) < w → p ∈ s) :
    log w ≤ ∏ p ∈ s, (1 - (p:ℝ)⁻¹)⁻¹ := by
  let n := ⌈w⌉₊ - 1
  have hw0 : 0 < w := by linarith
  have hn : n + 1 = ⌈w⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr hw0)
  have hn' : (n:ℝ) < w := by
    have hle := Nat.ceil_lt_add_one hw0.le
    rw [← hn,Nat.cast_add,Nat.cast_one] at hle
    linarith
  have h0 : ∀ {p : ℕ}, p.Prime → ‖powerHom (-1) p‖ < 1 := by
    intro p hp
    rw [powerHom_apply,Real.rpow_neg_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith [inv_prime_le_half hp]
  have hv := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric h0 s).2
  have hsub : ∀ i ∈ Icc 1 n, i ∈ Nat.factoredNumbers s := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact Nat.mem_factoredNumbers_iff_forall_le.mpr ⟨by omega,fun p hp hpr _ =>
      ht p hpr (lt_of_le_of_lt (by exact_mod_cast hp.trans h2) hn')⟩
  let E : ↥(Icc 1 n) ↪ ↥(Nat.factoredNumbers s) :=
    ⟨fun x => ⟨x.1,hsub x.1 x.2⟩,fun _ _ he => Subtype.ext (congrArg (fun z : ↥(Nat.factoredNumbers s) => z.val) he)⟩
  have ht' := hv.summable.sum_le_tsum (univ.map E) (fun i _ => by rw [powerHom_apply]; positivity)
  rw [hv.tsum_eq,sum_map,filter_true_of_mem hs] at ht'
  simp only [E,powerHom_apply,rpow_neg_one] at ht'
  have hh := (log_le_log hw0 (show w ≤ ((n+1:ℕ):ℝ) by rw [hn]; exact Nat.le_ceil w)).trans
    (log_add_one_le_harmonic n)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  apply hh.trans
  rw [← Finset.sum_attach (Icc 1 n) (fun i => (i:ℝ)⁻¹),Finset.attach_eq_univ]
  exact ht'

end GroupIntersective
