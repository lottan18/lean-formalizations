import FunctionFieldSarkozy.Corollary

/-! Proposition 9.1. Restrict the summation to triples with the three
divisibilities forced by the frequency, and apply Corollary 9.1. -/
namespace FunctionFieldSarkozy.Paper.Tail
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {N R : ℕ} {ρ : AddChar K[X] ℂ}

theorem freq_good (v : Rows K R) (h : Small N (freq v)) : Good N (denom (freq v)) := by
  obtain ⟨r,hr,hd⟩ := denominator_exists h
  have hp (x : LocalTuple K R) : Period (primorial K R) (combined x) :=
    ((denominator_combined x).2 _).mpr (modulus_dvd_primorial x)
  have he := (primorial_squarefree K R).squarefree_of_dvd
    (period_iff.mp (((hp v.1).mul (hp v.2.1)).mul (hp v.2.2)))
  exact ⟨by rw [denom_eq hr]; exact hr.1,he,by rw [denom_eq hr]; exact hd⟩

omit [Fintype K] in
theorem freq_dvd (χ θ ψ : AddChar K[X] ℂ) :
    denom χ ∣ denom (χ*θ*ψ)*denom θ*denom ψ := by
  have h := (((period_denom (χ*θ*ψ)).dvd
    ((dvd_mul_right _ (denom θ)).trans (dvd_mul_right _ (denom ψ)))).mul
      ((period_denom ψ).inv.dvd (dvd_mul_left _ _))).mul
        ((period_denom θ).inv.dvd ((dvd_mul_left _ _).trans (dvd_mul_right _ _)))
  rw [mul_inv_cancel_right,mul_inv_cancel_right] at h
  exact period_iff.mp h

theorem valid_mods (v : Rows K R) : valid (denom (freq v)) (mods v) := by
  have hs (x : LocalTuple K R) := (primorial_squarefree K R).squarefree_of_dvd
    (modulus_dvd_primorial x)
  refine ⟨modulus_monic _,hs _,modulus_monic _,hs _,modulus_monic _,hs _,?_,?_,?_⟩
  · simpa only [mods,freq,denom_eq (denominator_combined _)] using
      freq_dvd (combined v.1) (combined v.2.1) (combined v.2.2)
  · have he : combined v.2.1 * combined v.2.2 * combined v.1 = freq v := by
      rw [mul_comm _ (combined v.1),← mul_assoc]; rfl
    simpa only [mods,he,denom_eq (denominator_combined _)] using
      freq_dvd (combined v.2.1) (combined v.2.2) (combined v.1)
  · have he : combined v.2.2 * combined v.1 * combined v.2.1 = freq v := by
      rw [mul_assoc,mul_comm (combined v.2.2)]; rfl
    simpa only [mods,he,denom_eq (denominator_combined _)] using
      freq_dvd (combined v.2.2) (combined v.1) (combined v.2.1)

omit [Fintype K] in
theorem high {p : Three K} (h : ¬inside N p) : N/12 < highest p := by
  unfold inside at h
  unfold highest
  omega

theorem ram_bound {b : ℝ → ℝ} (h : localBound b) (s : K[X]) (hm : s.Monic) (hs : Squarefree s) :
    |ram b s| * tau s ^ 3 ≤ W s := by
  have he : size s = ∏ p ∈ factors s, size p := by
    simp only [size,prod_pow_eq_pow_sum,factors_mass hm hs]
  have hb : |ram b s| * size s ≤ tau s ^ 2 := by
    rw [ram,abs_prod,he,← prod_mul_distrib]
    calc
      _ ≤ ∏ _p ∈ factors s, (4:ℝ) := by
        first | apply prod_le_prod (fun p _ => mul_nonneg (abs_nonneg _) (size_pos _).le) | apply prod_le_prod₀ (fun p _ => mul_nonneg (abs_nonneg _) (size_pos _).le)
        intro p hp
        apply h
        unfold size
        exact_mod_cast (show 2 ≤ (Fintype.card K)^p.natDegree from
          Nat.one_lt_pow (mem_primes.mp (mem_filter.mp hp).1).2.1.natDegree_pos.ne'
            Fintype.one_lt_card)
      _ = _ := by rw [prod_const,tau,← pow_mul,mul_comm,pow_mul]; norm_num
  rw [W,le_div_iff₀ (size_pos _),mul_right_comm,show 5 = 2+3 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_right hb (pow_nonneg (tau_pos _).le _)

theorem tau_ge_one (s : K[X]) : 1 ≤ tau s := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem amp_bound {p : Three K} {r : K[X]} (h : valid r p) :
    ‖amp p‖ * (tau p.1 ^ 3 * tau p.2.1 ^ 3) ≤ mass r p := by
  obtain ⟨h1,h2,h3,h4,h5,h6,_⟩ := h
  have ha := ram_bound lambda_local_bound _ h1 h2
  have hb := ram_bound lambda_local_bound _ h3 h4
  have hc := ram_bound h_local_bound _ h5 h6
  have ht := one_le_pow₀ (n:=3) (tau_ge_one r)
  have ht' := one_le_pow₀ (n:=3) (tau_ge_one p.2.2)
  have hd := mul_le_mul (mul_le_mul (mul_le_mul ht ha
    (mul_nonneg (abs_nonneg _) (pow_nonneg (tau_pos _).le _)) (by linarith)) hb
    (mul_nonneg (abs_nonneg _) (pow_nonneg (tau_pos _).le _))
      (mul_nonneg (by linarith) (W_pos _).le)) ((le_mul_of_one_le_right (abs_nonneg _) ht').trans hc)
      (abs_nonneg _) (mul_nonneg (mul_nonneg (by linarith) (W_pos _).le) (W_pos _).le)
  simp only [amp,norm_mul,Complex.norm_real,Real.norm_eq_abs,mass]
  exact le_trans (le_of_eq (by ring)) hd

theorem grouped (w : Rows K (N/4)) (hw : w ∈ dropped N ρ) :
    (∑ v ∈ (dropped N ρ).filter (fun v => mods v = mods w), row v) =
      amp (mods w) * ∑ v : Rows K (N/4),
        if freq v = freq w ∧ mods v = mods w then twists v else 0 := by
  obtain ⟨he,hi⟩ := (mem_filter.mp hw).2
  rw [dropped,filter_filter,sum_filter,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : mods v = mods w
  · by_cases hf : freq v = ρ <;> simp [h,he,hf,hi,row]
  · simp [h]

theorem grouped_bound (h : ringChar K ≠ 2) {p : Three K}
    (hp : p ∈ (dropped N ρ).image mods) :
    ‖∑ v ∈ (dropped N ρ).filter (fun v => mods v = p), row v‖ ≤ mass (denom ρ) p := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  rw [grouped v hv,norm_mul,← (mem_filter.mp hv).2.1]
  exact (mul_le_mul_of_nonneg_left (corollary_9_1 h v) (norm_nonneg _)).trans
    (amp_bound (valid_mods v))

end
end FunctionFieldSarkozy.Paper.Tail
