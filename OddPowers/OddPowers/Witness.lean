import OddPowers.Main

/-! # The van der Corput witness following (1.9)

Use a slightly smaller cutoff to put the entire support in [1,N].
The assertion is asymptotic, since no such normalized coefficients
can exist when N < s. Frequencies α are real representatives modulo 1. -/
noncomputable section
open Filter Finset Real CircleMethod
namespace OddPowers

variable {k s M N : ℕ} {σ δ ρ : ℝ}

/-- The two properties of the normalized coefficients stated after (1.9). -/
def Witness (k s : ℕ) (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ w : ℕ → ℝ,
    (∀ n, 0 ≤ w n) ∧ (∀ n, w n ≠ 0 → n ∈ Icc 1 N ∧ Represents k s n) ∧
    (∑ n ∈ Icc 1 N, w n) = 1 ∧
    ∀ α : ℝ, -(C * (N:ℝ)^(-τ+ε)) ≤
      (∑ n ∈ Icc 1 N, (w n:ℂ)*stdExp (n*α)).re

private lemma witness_support (hs : 0 < s) (h : s*M^k ≤ N) (n : ℕ)
    (hn : weight k s M ρ n ≠ 0) : n ∈ Icc 1 N ∧ Represents k s n := by
  have h' := weight_support k s M ρ n hn
  refine ⟨mem_Icc.mpr ⟨?_,?_⟩,h'⟩
  · obtain ⟨a,ha,rfl⟩ := h'
    exact sum_pos (fun i _ => pow_pos (ha i) _) ⟨⟨0,hs⟩,mem_univ _⟩
  obtain ⟨a,ha,_⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨ha₁,rfl⟩ := mem_filter.mp ha
  exact (total_le _ ha₁).trans h

private lemma witness_sum (hs : 0 < s) (h : s*M^k ≤ N) (ρ α : ℝ) :
    transform (weight k s M ρ) α =
      ∑ n ∈ Icc 1 N, 2*weight k s M ρ n * wave n α := by
  refine tsum_eq_sum (s:=Icc 1 N) ?_
  intro n hn
  have hz : weight k s M ρ n = 0 := by
    by_contra hh
    exact hn (witness_support hs h n hh).1
  rw [hz,mul_zero,zero_mul]

private lemma witness_normalize (hs : 0 < s) (h : s*M^k ≤ N)
    {B : ℝ} (hpos : 0 < transform (weight k s M ρ) 0)
    (hb : ∀ α, -(B * transform (weight k s M ρ) 0) ≤ transform (weight k s M ρ) α) :
    ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧
      (∀ n, w n ≠ 0 → n ∈ Icc 1 N ∧ Represents k s n) ∧
      (∑ n ∈ Icc 1 N, w n) = 1 ∧
      ∀ α : ℝ, -B ≤ (∑ n ∈ Icc 1 N, (w n:ℂ)*stdExp (n*α)).re := by
  let T := transform (weight k s M ρ) 0
  have hT : 0 < T := hpos
  refine ⟨fun n => 2*weight k s M ρ n / T,?_,?_,?_,?_⟩
  · intro n
    unfold weight
    exact div_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity)) hT.le
  · intro n hn
    apply witness_support hs h n (ρ:=ρ)
    exact fun hz => hn (by simp only [hz,mul_zero,zero_div])
  · rw [← sum_div]
    have he := witness_sum hs h ρ 0
    simp only [wave,mul_zero,cos_zero,mul_one] at he
    rw [← he]
    exact div_self hT.ne'
  intro α
  have he (n : ℕ) :
      (((2*weight k s M ρ n / T:ℝ):ℂ)*stdExp (n*α)).re =
      2*weight k s M ρ n * wave n α / T := by
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      stdExp,Complex.exp_re,wave,Int.cast_natCast]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat]
    ring_nf
    simp
  rw [Complex.re_sum]
  simp_rw [he]
  rw [← sum_div,← witness_sum hs h,le_div_iff₀ hT,neg_mul]
  exact hb α

private lemma witness_cutoff (hk : 1 ≤ k) (hs : 1 ≤ s) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ M : ℕ, m ≤ M ∧ 1 ≤ M ∧ s*M^k ≤ N ∧
      (M:ℝ) ≤ (N:ℝ)^(k:ℝ)⁻¹ ∧ (N:ℝ) ≤ (2*(s:ℝ))^k*(M:ℝ)^k := by
  have hs1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs0 := zero_lt_one.trans_le hs1
  have hu : 0 < (k:ℝ)⁻¹ := by positivity
  have ht := (tendsto_rpow_atTop hu).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (((m:ℝ)+1)*s))] with N hN
  let X := (N:ℝ)^(k:ℝ)⁻¹
  let M := ⌊X/s⌋₊
  change ((m:ℝ)+1)*s ≤ X at hN
  have hM : m+1 ≤ M := Nat.le_floor (by push_cast; exact (le_div_iff₀ hs0).mpr hN)
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hX0 : 0 ≤ X := by unfold X; positivity
  have hX : X^k = (N:ℝ) := rpow_inv_natCast_pow (by positivity) (by omega)
  have hMa : (M:ℝ)*s ≤ X := (le_div_iff₀ hs0).mp (Nat.floor_le (by positivity))
  have hMb : X < ((M:ℝ)+1)*s := (div_lt_iff₀ hs0).mp (Nat.lt_floor_add_one _)
  refine ⟨M,by omega,by omega,?_,(le_mul_of_one_le_right (by positivity) hs1).trans hMa,?_⟩
  · have he := pow_le_pow_left₀ (by positivity) hMa k
    rw [mul_pow,hX,mul_comm] at he
    have hf := (mul_le_mul_of_nonneg_right (le_self_pow₀ hs1 (by omega : k ≠ 0))
      (by positivity : 0 ≤ (M:ℝ)^k)).trans he
    exact_mod_cast hf
  rw [← mul_pow,← hX]
  apply pow_le_pow_left₀ hX0
  nlinarith


private lemma witness_error (hk : 1 ≤ k) (hs : s ≤ k) (hσ : σ ≤ 1) (hd : 0 ≤ δ)
    {ε : ℝ} (hε : 0 < ε) (hd' : 3*(s:ℝ)*δ ≤ ε) {C : ℝ} (hC : 0 < C)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (h₁ : (M:ℝ) ≤ (N:ℝ)^(k:ℝ)⁻¹)
    (h₂ : (N:ℝ) ≤ (2*(s:ℝ))^k*(M:ℝ)^k) :
    C * ((M:ℝ)^(1-σ+2*δ))^s ≤ C * (2*(s:ℝ))^k / height s *
      (N:ℝ)^(-save k (s*σ)+ε) * (height s * ((M:ℝ)^(1-δ))^s) := by
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hN0 := zero_lt_one.trans_le hN1
  have hp := power_nonneg hk hs hσ hd
  have he : (M:ℝ)^power k s σ δ ≤ (N:ℝ)*(N:ℝ)^(-save k (s*σ)+ε) := by
    apply (rpow_le_rpow (by positivity) h₁ hp).trans
    rw [← rpow_mul hN0.le]
    have he := rpow_le_rpow_of_exponent_le hN1 (power_exponent (σ:=σ) hk hε hd')
    rw [show 1-save k (s*σ)+ε = 1+(-save k (s*σ)+ε) by ring,
      rpow_add hN0,rpow_one] at he
    exact he
  have hr := height_pos s
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (M:ℝ)^k)
  rw [mul_assoc,power_identity hM]
  calc
    _ ≤ C*(((2*(s:ℝ))^k*(M:ℝ)^k*(N:ℝ)^(-save k (s*σ)+ε))*((M:ℝ)^(1-δ))^s) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact he.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
    _ = _ := by field_simp

theorem vdc_witness (hk : 1 < k) (ho : Odd k) (hs : 0 < s)
    (he : Even s) (hsk : s ≤ k) (hσ : Admissible k σ) : Witness k s (save k (s*σ)) := by
  have hsk' := lt_of_le_of_ne hsk (by rintro rfl; exact Nat.not_even_iff_odd.mpr ho he)
  intro ε hε
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast hs
  let δ := min 1 (ε/(3*s))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := min_le_left _ _
  have hd'' : 3*(s:ℝ)*δ ≤ ε := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  obtain ⟨C,hC,hc⟩ := weighted_lower hk ho he hsk' hσ hd
  obtain ⟨m,hm⟩ := eventually_atTop.1 (tail_eventually hk.le hd hd')
  have hσ1 : σ ≤ 1 := le_trans (le_mul_of_one_le_left hσ.1.le
    (show 1 ≤ (k:ℝ) by exact_mod_cast hk.le)) (hσ.limit hk)
  have hr := height_pos s
  refine ⟨C * (2*(s:ℝ))^k / height s,by positivity,?_⟩
  filter_upwards [witness_cutoff hk.le hs m,eventually_ge_atTop 1] with N h hN
  obtain ⟨M,hmM,hM,hMN,h₁,h₂⟩ := h
  have ht := weight_near (s:=s) hk.le hM hd hd' (le_refl 0) (by simp)
  refine witness_normalize hs hMN (lt_of_lt_of_le (by positivity) ht) ?_
  intro α
  rw [weight_power k s M _ α]
  apply le_trans _ (hc M hM (hm M hmM) α)
  exact neg_le_neg ((witness_error hk.le hsk hσ1 hd.le hε hd'' hC hN hM h₁ h₂).trans
    (mul_le_mul_of_nonneg_left ht (by positivity)))

theorem vdc_witness_classical (hk : 1 < k) (ho : Odd k) (hs : 0 < s) (he : Even s)
    (hsk : s ≤ k) : Witness k s (save k (s*((2:ℝ)^(1-(k:ℝ))))) :=
  vdc_witness hk ho hs he hsk (classical_admissible (odd_degree hk ho))

end OddPowers
