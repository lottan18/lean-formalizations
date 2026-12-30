import GroupIntersective.MajorMain

/-! The local factor following (9.7). Keep the assertion from §6
separate from the product estimate actually used in §9. -/
noncomputable section
open Real Filter Finset Polynomial GroupIntersective.Sieve
namespace GroupIntersective

def SectionSixBound {h : ℤ[X]} (hi : IsIntersective h) : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → ∀ p : ℕ, p.Prime →
    let f := auxiliary hi ℓ
    1 < gamma f p → j f p ≤ p^(gamma f p - 1)*(p-1)

def ExceptionalProduct {h : ℤ[X]} (hi : IsIntersective h) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ 1 < gamma (auxiliary hi ℓ) p) →
    ∏ p ∈ s, (localFactor (auxiliary hi ℓ) p)⁻¹ ≤ B

theorem exceptional_of_section_six {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hj : SectionSixBound hi) : ExceptionalProduct hi := by
  obtain ⟨B,hB,hprod⟩ := equation_7_1 hi hk
  refine ⟨B,by positivity,?_⟩
  intro ℓ hℓ s hs
  let f := auxiliary hi ℓ
  have hd : 2 ≤ f.natDegree := by unfold f; rwa [auxiliary_degree hi hℓ]
  have hu : ∏ p ∈ s, (p:ℝ)^(gamma f p-1) ≤ B := by
    exact_mod_cast hprod ℓ hℓ s (fun p hp => (hs p hp).1)
  refine le_trans (prod_le_prod₀ (fun p hp =>
    (inv_pos.mpr (localFactor_pos hd (hs p hp).1)).le) ?_) hu
  intro p hp
  obtain ⟨hpr,hg⟩ := hs p hp
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hpr.one_le
  have hp0 := hpr.pos
  have hf := localFactor_pos hd hpr
  apply le_trans _ (pow_le_pow_right₀ hp1 (show 1 ≤ gamma f p-1 by unfold f; omega))
  rw [pow_one,inv_le_iff_one_le_mul₀ hf,localFactor]
  have ht : (j f p:ℝ) ≤ (p:ℝ)^(gamma f p-1)*((p:ℝ)-1) := by
    have hc := Nat.cast_le (α:=ℝ) |>.mpr (hj ℓ hℓ p hpr hg)
    rwa [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hpr.one_le,Nat.cast_one] at hc
  have he : (p:ℝ)^gamma f p = (p:ℝ)^(gamma f p-1)*p := by
    rw [← pow_succ,Nat.sub_add_cancel (gamma_pos f p)]
  rw [he]
  field_simp
  linarith

theorem two_pow_omega {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q → (2:ℝ)^Q.primeFactors.card ≤ C*(Q:ℝ)^η := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hη).eventually_ge_atTop 2)
  obtain ⟨N,hN⟩ := exists_nat_gt x
  refine ⟨(2:ℝ)^N,by positivity,?_⟩
  intro Q hQ
  let s := Q.primeFactors
  have hsmall : ∏ p ∈ s with p < N, (2:ℝ) ≤ 2^N := by
    rw [prod_const]
    have hsub : s.filter (· < N) ⊆ range N := fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    exact pow_le_pow_right₀ (by norm_num) ((card_le_card hsub).trans_eq (card_range _))
  have hbig : ∏ p ∈ s with ¬p < N, (2:ℝ) ≤ ∏ p ∈ s, (p:ℝ)^η := by
    apply le_trans (b:=∏ p ∈ s with ¬p < N, (p:ℝ)^η)
    · apply prod_le_prod₀ (fun _ _ => by norm_num)
      exact fun p hp => hx p (hN.le.trans (by exact_mod_cast le_of_not_gt (mem_filter.mp hp).2))
    · apply prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _) (fun _ _ => by positivity)
      exact fun p hp _ => one_le_rpow
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le) hη.le
  rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity),← Nat.cast_prod] at hbig
  have hq : (∏ p ∈ s, p) ≤ Q := Nat.le_of_dvd hQ (Nat.prod_primeFactors_dvd _)
  rw [← prod_const,← prod_filter_mul_prod_filter_not s (· < N)]
  exact mul_le_mul hsmall (hbig.trans (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hq) hη.le)) (by positivity) (by positivity)

theorem ordinary_factors {f : ℤ[X]} (hd : 2 ≤ f.natDegree)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ gamma f p = 1) :
    ∏ p ∈ s, (localFactor f p)⁻¹ ≤ ((2*f.natDegree+1:ℕ):ℝ)^(2*f.natDegree+1)*(2:ℝ)^s.card := by
  let N := 2*f.natDegree+1
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by unfold N; omega)
  have hp : ∀ p ∈ s, 0 < localFactor f p := fun p h => localFactor_pos hd (hs p h).1
  rw [← prod_filter_mul_prod_filter_not s (· < N)]
  apply mul_le_mul _ _ (prod_nonneg fun p h => (inv_pos.mpr (hp p (mem_filter.mp h).1)).le)
    (by positivity)
  · have hsub : s.filter (· < N) ⊆ range N := fun _ h => mem_range.mpr (mem_filter.mp h).2
    apply le_trans _ (pow_le_pow_right₀ hN ((card_le_card hsub).trans_eq (card_range _)))
    rw [← prod_const]
    apply prod_le_prod₀ (fun p h => (inv_pos.mpr (hp p (mem_filter.mp h).1)).le)
    intro p h
    obtain ⟨hh,hl⟩ := mem_filter.mp h
    have hh' := localFactor_lower hd (hs p hh).1
    rw [(hs p hh).2,pow_one] at hh'
    exact ((inv_le_iff_one_le_mul₀ (hp p hh)).mpr hh').trans (by exact_mod_cast hl.le)
  · apply le_trans _ (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
      (card_filter_le s (fun p => ¬ p < N)))
    rw [← prod_const]
    apply prod_le_prod₀ (fun p h => (inv_pos.mpr (hp p (mem_filter.mp h).1)).le)
    intro p h
    obtain ⟨hh,hl⟩ := mem_filter.mp h
    obtain ⟨hpr,hg⟩ := hs p hh
    have hj := (le_min_iff.mp (j_prime hd hpr hg)).1
    have hle : 2*(j f p:ℝ) ≤ p := by
      exact_mod_cast (show 2*j f p ≤ p by unfold N at hl; omega)
    have hp0 := hpr.pos
    rw [inv_le_iff_one_le_mul₀ (hp p hh),localFactor,hg,pow_one]
    field_simp
    linarith

def completePrimes (f : ℤ[X]) (U : ℝ) (Q : ℕ) :=
  (smallPrimes U).filter fun p => p^gamma f p ∣ Q

theorem J_times_mainFactor {f : ℤ[X]} (hd : 2 ≤ f.natDegree) (U : ℝ) (Q : ℕ) :
    J f U * mainFactor f U Q = ∏ p ∈ completePrimes f U Q, (localFactor f p)⁻¹ := by
  have hpos := (mainFactor_bounds hd U Q).1
  rw [J,← prod_filter_mul_prod_filter_not (smallPrimes U) (fun p => p^gamma f p ∣ Q),
    mul_assoc,prod_inv_distrib (s:=(smallPrimes U).filter (fun p => ¬p^gamma f p ∣ Q)),
    show (∏ p ∈ smallPrimes U with ¬p^gamma f p ∣ Q, localFactor f p) = mainFactor f U Q by rfl,
    inv_mul_cancel₀ hpos.ne',mul_one]
  rfl

theorem local_major_bound {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hP : ExceptionalProduct hi) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ Q : ℕ) (U : ℝ), 0 < ℓ → 0 < Q →
      let f := auxiliary hi ℓ
      J f U * mainFactor f U Q ≤ C*(Q:ℝ)^η := by
  obtain ⟨B,hB,hbound⟩ := hP
  obtain ⟨D,hD,homega⟩ := two_pow_omega hη
  let N := 2*h.natDegree+1
  have hN : 0 < N := by unfold N; omega
  refine ⟨B*((N:ℝ)^N*D),by positivity,?_⟩
  intro ℓ Q U hℓ hQ f
  let s := completePrimes f U Q
  let t := s.filter (fun p => ¬ 1 < gamma f p)
  have he : f.natDegree = h.natDegree := auxiliary_degree hi hℓ
  have hd : 2 ≤ f.natDegree := by rwa [he]
  have hp : ∀ p ∈ s, p.Prime := fun p h => (mem_smallPrimes.mp (mem_filter.mp h).1).1
  have hsub : t ⊆ Q.primeFactors := by
    intro p h
    have hh := (mem_filter.mp h).1
    exact Nat.mem_primeFactors.mpr ⟨hp p hh,
      (dvd_pow_self p (gamma_pos f p).ne').trans (mem_filter.mp hh).2,hQ.ne'⟩
  have h₁ := hbound ℓ hℓ (s.filter (fun p => 1 < gamma f p))
    (fun p h => ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  have h₂ := ordinary_factors hd t (fun p h => ⟨hp p (mem_filter.mp h).1,
    le_antisymm (not_lt.mp (mem_filter.mp h).2) (gamma_pos f p)⟩)
  rw [he] at h₂
  have ht : (2:ℝ)^t.card ≤ D*(Q:ℝ)^η :=
    (pow_le_pow_right₀ (by norm_num) (card_le_card hsub)).trans (homega Q hQ)
  rw [J_times_mainFactor hd,← prod_filter_mul_prod_filter_not s (fun p => 1 < gamma f p)]
  apply le_trans (mul_le_mul h₁ (h₂.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (prod_nonneg fun p h => (inv_pos.mpr (localFactor_pos hd (hp p (mem_filter.mp h).1))).le)
    hB.le)
  exact le_of_eq (by unfold N; ring)

end GroupIntersective
