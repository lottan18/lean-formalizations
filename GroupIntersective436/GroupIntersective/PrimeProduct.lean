import GroupIntersective.Mertens

/-! Weighted prime products. The interval form supplies the
dimension estimate needed in (A.1). -/
noncomputable section
open Real Finset
namespace GroupIntersective

theorem mertens_interval {s : Finset ℕ} {w z : ℝ} (hw : 2 ≤ w) (hz : w ≤ z)
    (hs : ∀ p ∈ s, p.Prime ∧ w ≤ (p:ℝ) ∧ (p:ℝ) ≤ z) :
    ∏ p ∈ s, (1 - (p:ℝ)⁻¹)⁻¹ ≤ mertensConstant * (log z / log w) := by
  have hlog := log_pos (show 1 < w by linarith)
  have hsub : s ⊆ smallPrimes z := fun p hp =>
    mem_smallPrimes.mpr ⟨(hs p hp).1,(hs p hp).2.2⟩
  let t := smallPrimes z \ s
  have ht : log w ≤ ∏ p ∈ t, (1 - (p:ℝ)⁻¹)⁻¹ := by
    refine mertens_lower hw (fun _ hp => (mem_smallPrimes.mp (mem_sdiff.mp hp).1).1) ?_
    intro p hp hx
    exact mem_sdiff.mpr ⟨mem_smallPrimes.mpr ⟨hp,hx.le.trans hz⟩,fun h => hx.not_ge (hs p h).2.1⟩
  rw [← mul_div_assoc,le_div_iff₀ hlog,mul_comm]
  apply (mul_le_mul_of_nonneg_right ht ?_).trans
  · rw [prod_sdiff hsub]
    exact mertens_upper (hw.trans hz)
  · exact prod_nonneg fun p hp => inv_nonneg.mpr (by linarith [inv_prime_le_half (hs p hp).1])

theorem weight_pos {k p : ℕ} (hk : k < p) :
    0 < 1 - (k:ℝ) / p := by
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  exact sub_pos.mpr ((div_lt_one hp).mpr (by exact_mod_cast hk))

private theorem weighted_factor {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (1 - (k:ℝ)/p)⁻¹ ≤
      exp (((k:ℝ)+1)*k^2 * ((p:ℝ)^2)⁻¹) * ((1 - (p:ℝ)⁻¹)⁻¹)^k := by
  have hkp : (k:ℝ)+1 ≤ p := by exact_mod_cast hk
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hk0 := weight_pos hk
  have hl : exp ((p:ℝ)⁻¹) ≤ (1 - (p:ℝ)⁻¹)⁻¹ := by
    have h1 : 0 < 1 - (p:ℝ)⁻¹ := by linarith [inv_prime_le_half hp]
    rw [Real.le_log_iff_exp_le (inv_pos.mpr h1) |>.symm,log_inv]
    linarith [log_le_sub_one_of_pos h1]
  have he : log ((1 - (k:ℝ)/p)⁻¹) ≤ ((k:ℝ)+1)*k^2*((p:ℝ)^2)⁻¹ + k*(p:ℝ)⁻¹ := by
    apply (log_le_sub_one_of_pos (inv_pos.mpr hk0)).trans
    have hj : (1 - (k:ℝ)/p)⁻¹ ≤ k+1 := by
      rw [← one_div,div_le_iff₀ hk0]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hkp (Nat.cast_nonneg (α:=ℝ) k)]
    calc
      _ = ((1 - (k:ℝ)/p)⁻¹)*k^2*((p:ℝ)^2)⁻¹ + k*(p:ℝ)⁻¹ := by
        have hn : (0:ℝ) < p - (k:ℝ) := by linarith
        field_simp
        ring
      _ ≤ _ := by gcongr
  rw [Real.log_le_iff_le_exp (inv_pos.mpr hk0),Real.exp_add,Real.exp_nat_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hl _) (exp_pos _).le)

def weightConstant (k : ℕ) :=
  exp (((k:ℝ)+1)*k^2 * (∑' n : ℕ, ((n:ℝ)^2)⁻¹)) * mertensConstant^k

theorem weightConstant_pos (k : ℕ) : 0 < weightConstant k :=
  mul_pos (exp_pos _) (pow_pos mertensConstant_pos k)

theorem weighted_interval {s : Finset ℕ} {w z : ℝ} (hw : 2 ≤ w) (hz : w ≤ z)
    {k : ℕ} (hs : ∀ p ∈ s, p.Prime ∧ w ≤ (p:ℝ) ∧ (p:ℝ) ≤ z) (hk : ∀ p ∈ s, k < p) :
    ∏ p ∈ s, (1 - (k:ℝ) / p)⁻¹ ≤ weightConstant k * (log z / log w)^k := by
  have hsum : ∑ n ∈ s, ((n:ℝ)^2)⁻¹ ≤ ∑' n : ℕ, ((n:ℝ)^2)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).sum_le_tsum s (fun _ _ => by positivity)
  have hp : 0 ≤ ∏ p ∈ s, (1 - (p:ℝ)⁻¹)⁻¹ :=
    prod_nonneg fun p hp => inv_nonneg.mpr (by linarith [inv_prime_le_half (hs p hp).1])
  apply (prod_le_prod₀ (fun p h => (inv_pos.mpr (weight_pos (hk p h))).le)
    (fun p h => weighted_factor (hs p h).1 (hk p h))).trans
  rw [prod_mul_distrib,prod_pow,← Real.exp_sum,← mul_sum,weightConstant,mul_assoc (exp _) (mertensConstant^k),← mul_pow]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by positivity)))
    (pow_le_pow_left₀ hp (mertens_interval hw hz hs) k) (pow_nonneg hp _) (exp_pos _).le

end GroupIntersective
