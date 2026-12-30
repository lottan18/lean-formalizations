import OddPowers.Weyl

/-! The prime power test following (1.1). We average the numerators
1 + b p^(k-1) rather than evaluate each complete sum separately.
Orthogonality leaves precisely the multiples of p, so this also
proves k σ ≤ 1 directly from admissibility. -/

noncomputable section
open Filter CircleMethod Finset
namespace OddPowers

variable {k p : ℕ} {σ δ C : ℝ}

private def numerator (k p b : ℕ) := 1 + b * p^(k-1)

private lemma numerator_coprime (hk : 2 ≤ k) (p b : ℕ) :
    IsCoprime (numerator k p b : ℤ) ((p^k : ℕ):ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime]
  simp only [Int.natAbs_natCast,numerator]
  apply Nat.Coprime.pow_right
  have he : p^(k-1) = p^(k-2)*p := by rw [← pow_succ]; congr; omega
  rw [he,← mul_assoc,Nat.coprime_add_mul_right_left]
  exact Nat.coprime_one_left _

private lemma average_term (hk : 2 ≤ k) (hp : Nat.Prime p) (n : ℕ) :
    ∑ b ∈ range p, term k ((numerator k p b:ℝ)/(p^k:ℕ)) n =
      if p ∣ n then (p:ℂ) else 0 := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  let t := (n:ℝ)^k
  have he (b : ℕ) :
      term k ((numerator k p b:ℝ)/(p^k:ℕ)) n =
      stdExp (t/(p:ℝ)^k) * (stdExp (t/p))^b := by
    rw [term,← stdExp_nat_mul,← stdExp_add]
    congr 1
    unfold numerator t
    push_cast
    have he : (p:ℝ)^k = (p:ℝ)^(k-1)*p := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [he]
    field_simp
  simp_rw [he]
  rw [← mul_sum]
  by_cases h : p ∣ n
  · obtain ⟨m,hm⟩ := h
    have hu : stdExp (t/(p:ℝ)^k) = 1 := by
      unfold t
      rw [hm,Nat.cast_mul,mul_pow,mul_div_cancel_left₀ _ (by positivity)]
      exact_mod_cast stdExp_natCast (m^k)
    have hv : stdExp (t/p) = 1 := by
      obtain ⟨l,hl⟩ := dvd_pow (show p ∣ n from ⟨m,hm⟩) (by omega : k ≠ 0)
      unfold t
      rw [← Nat.cast_pow,hl,Nat.cast_mul,mul_div_cancel_left₀ _ hp0.ne',stdExp_natCast]
    simp [hu,hv,show p ∣ n from ⟨m,hm⟩]
  · have hn : stdExp (t/p) ≠ 1 := by
      have : NeZero p := ⟨hp.ne_zero⟩
      have hj := stdExp_div_eq_stdAddChar (q:=p) ((n^k:ℕ):ℤ)
      rw [Int.cast_natCast,Int.cast_natCast] at hj
      unfold t
      rw [← Nat.cast_pow,hj,← (ZMod.stdAddChar (N:=p)).map_zero_eq_one]
      exact fun h' => h (hp.dvd_of_dvd_pow
        ((ZMod.natCast_eq_zero_iff _ _).mp (ZMod.injective_stdAddChar h')))
    have hu : stdExp (t/p)^p = 1 := by
      rw [← stdExp_nat_mul,mul_div_cancel₀ _ hp0.ne']
      unfold t
      exact_mod_cast stdExp_natCast (n^k)
    rw [geom_sum_eq hn,hu,sub_self,zero_div,mul_zero,if_neg h]

private lemma count_multiples (hk : 2 ≤ k) (hp : Nat.Prime p) :
    #((Icc 1 (p^k)).filter (fun n => p ∣ n)) = p^(k-1) := by
  have he : p^k = p*p^(k-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have hs : (Icc 1 (p^k)).filter (fun n => p ∣ n) =
      (Icc 1 (p^(k-1))).image (fun n => p*n) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hl,hu⟩,m,rfl⟩
      rw [he] at hu
      exact ⟨m,⟨Nat.pos_of_ne_zero (by intro h; simp [h] at hl),
        Nat.le_of_mul_le_mul_left hu hp.pos⟩,rfl⟩
    rintro ⟨m,⟨hm,hM⟩,rfl⟩
    rw [he]
    exact ⟨⟨Nat.mul_pos hp.pos hm,Nat.mul_le_mul_left _ hM⟩,dvd_mul_right _ _⟩
  rw [hs,card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hp.pos h),Nat.card_Icc,
    Nat.add_sub_cancel]

private lemma prime_test (hk : 2 ≤ k) (hp : Nat.Prime p) (h : WeylBound k σ δ C) :
    (p:ℝ)^(k-1) ≤ C * weylSize k σ δ (p^k:ℕ) (p^k:ℕ) := by
  let f (b n : ℕ) := term k ((numerator k p b:ℝ)/(p^k:ℕ)) n
  have he : ∑ b ∈ range p, ∑ n ∈ Icc 1 (p^k), f b n = ((p^(k-1):ℕ):ℂ)*p := by
    rw [sum_comm]
    unfold f
    simp_rw [average_term hk hp]
    rw [← sum_filter,sum_const,count_multiples hk hp,nsmul_eq_mul]
  have hb (b : ℕ) (_ : b ∈ range p) :
      ‖∑ n ∈ Icc 1 (p^k), f b n‖ ≤ C * weylSize k σ δ (p^k:ℕ) (p^k:ℕ) := by
    have hq := pow_pos hp.pos k
    apply h _ _ _ _ hq hq (numerator_coprime hk p b)
    rw [Int.cast_natCast,sub_self,abs_zero]
    positivity
  have hu := (norm_sum_le _ _).trans (sum_le_sum hb)
  rw [he,norm_mul,Complex.norm_natCast,Complex.norm_natCast,Nat.cast_pow,sum_const,card_range,
    nsmul_eq_mul,mul_comm] at hu
  exact le_of_mul_le_mul_left hu (by exact_mod_cast hp.pos)

theorem Admissible.limit (hk : 2 ≤ k) (hσ : Admissible k σ) : (k:ℝ)*σ ≤ 1 := by
  by_contra! h
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  let d := ((k:ℝ)*σ-1)/(2*k)
  have hd : 0 < d := by unfold d; exact div_pos (by linarith) (by positivity)
  obtain ⟨C,hC,hW⟩ := hσ.2 d hd
  have hδ : 0 < (k:ℝ)-1-k*(1-σ+d) := by
    have he : d*(2*k) = (k:ℝ)*σ-1 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hδ |>.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (C*3^σ)))
  obtain ⟨p,hnp,hp⟩ := Nat.exists_infinite_primes n
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hu := hn p hnp
  change C*3^σ < (p:ℝ)^((k:ℝ)-1-k*(1-σ+d)) at hu
  rw [Real.rpow_sub hp0,lt_div_iff₀ (by positivity),Real.rpow_natCast_mul hp0.le,
    ← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1 ≤ k),Real.rpow_natCast] at hu
  have hlo := (prime_test hk hp hW).trans (mul_le_mul_of_nonneg_left
    (weyl_diagonal hk hσ.1 (by exact_mod_cast pow_pos hp.pos k)) hC.le)
  rw [Nat.cast_pow,← mul_assoc] at hlo
  exact (not_lt.mpr hlo) (by simpa only [Nat.cast_one] using hu)

end OddPowers
