import GroupIntersective.Bands
/-! Equation (12.8) and the simultaneous cost of the selected primes.
The common multiple may include a prime twice if two selected bands
overlap. We count both copies in its logarithmic cost. -/
noncomputable section
open Real Finset
namespace GroupIntersective.Sparse

variable {d t r : ℕ} {B D : ℝ} {v : Fin d → ℕ}
  {P : Finset (ℕ × ℕ)}

theorem band_modulus (S : Finset ℕ) (hs : S ⊆ band r) :
    0 < ∏ p ∈ S, p^2 ∧
      log (↑(∏ p ∈ S, p^2):ℝ) ≤ 2*((S.card:ℝ)*(r+1)) := by
  have hp (p : ℕ) (h : p ∈ S) := mem_smallPrimes.mp (mem_filter.mp (hs h)).1
  refine ⟨prod_pos fun p h => pow_pos (hp p h).1.pos _,?_⟩
  rw [Nat.cast_prod,log_prod (fun p h => by have := (hp p h).1.pos; positivity)]
  calc
    _ ≤ ∑ _p ∈ S, 2*((r:ℝ)+1) := by
      apply sum_le_sum
      intro p h
      rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left ((log_le_iff_le_exp
        (by exact_mod_cast (hp p h).1.pos : 0 < (p:ℝ))).mpr (hp p h).2) (by norm_num)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem sample_coordinate (A : Finset ℤ) (ξ : ℝ) (f : ℕ × ℕ → ℕ)
    (h : ∀ z ∈ P, f z ∈ band r) (hB : 0 < B) (hd : 1 ≤ d)
    (hr : 1 ≤ r) (hp : B ≤ exp (r+1)) (hne : (band r).Nonempty) :
    ∃ R : ℕ, ∃ U ⊆ P, 0 < R ∧ log R ≤ 2*(r+1+B/d) ∧
      (∀ z ∈ U, (f z)^2 ∣ R) ∧ energy A ξ P ≤ factor B d r * energy A ξ U := by
  obtain ⟨hm,hm',hsize,hf⟩ := sample_size hB hd hr hp hne
  obtain ⟨S,hsub,hcard,hs⟩ := sample_energy A ξ f h hm hm'
  obtain ⟨hpos,hcost⟩ := band_modulus S hsub
  rw [hcard] at hcost
  refine ⟨_,P.filter (fun z => f z ∈ S),filter_subset _ _,hpos,hcost.trans
    (mul_le_mul_of_nonneg_left hsize (by norm_num)),?_,?_⟩
  · exact fun z hz => dvd_prod_of_mem (fun p => p^2) (mem_filter.mp hz).2
  · apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hm)
    apply hs.trans
    rw [← mul_assoc,mul_comm _ (factor _ _ _)]
    exact mul_le_mul_of_nonneg_right hf (sum_nonneg (fun _ _ => sq_nonneg _))

theorem samples (A : Finset ℤ) (ξ : ℝ) (hB : exp 1 ≤ B) (hd : 1 ≤ d)
    (hs : ∀ z ∈ P, InClass D B t d z) (hv : ∀ z ∈ P, bands B d z.1 = v)
    (hne : P.Nonempty) (I : Finset (Fin d)) :
    ∃ R : ℕ, ∃ U ⊆ P, 0 < R ∧
      log R ≤ ∑ i ∈ I, 2*((v i:ℝ)+1+B/d) ∧
      (∀ z ∈ U, (∏ i ∈ I, (largeAt B d z.1 i)^2) ∣ R) ∧
      energy A ξ P ≤ (∏ i ∈ I, factor B d (v i)) * energy A ξ U := by
  have hB0 := (exp_pos _).trans_le hB
  induction I using Finset.induction_on with
  | empty => exact ⟨1,P,Subset.rfl,by simp⟩
  | @insert i I hin ih =>
    obtain ⟨R,U,hU,hR,hl,hdiv,he⟩ := ih
    have hdata (z) (hz : z ∈ P) :
        1 ≤ v i ∧ B ≤ exp (v i+1) ∧ largeAt B d z.1 i ∈ band (v i) := by
      rw [← hv z hz]
      obtain ⟨h₁,h₂,h₃,_⟩ := band_data hB (large_card (hs z hz)) i
      exact ⟨h₁,h₂,h₃⟩
    obtain ⟨z,hz⟩ := hne
    obtain ⟨hr,hp,hm⟩ := hdata z hz
    obtain ⟨Q,V,hV,hQ,hl',hdiv',he'⟩ := sample_coordinate A ξ
      (fun z => largeAt B d z.1 i) (fun z hz => (hdata z (hU hz)).2.2)
      hB0 hd hr hp ⟨_,hm⟩
    refine ⟨Q*R,V,hV.trans hU,by positivity,?_,?_,?_⟩
    · rw [Nat.cast_mul,log_mul (by positivity) (by positivity),sum_insert hin]
      exact add_le_add hl' hl
    · intro z hv'
      rw [prod_insert hin]
      exact mul_dvd_mul (hdiv' z hv') (hdiv z (hV hv'))
    · apply he.trans
      rw [prod_insert hin,mul_comm (factor _ _ _),mul_assoc]
      exact mul_le_mul_of_nonneg_left he' (prod_nonneg fun _ _ => by unfold factor; positivity)

theorem equation_12_8 (A : Finset ℤ) (ξ : ℝ) (hB : exp 1 ≤ B) (hd : 1 ≤ d)
    (hs : ∀ z ∈ P, InClass D B t d z) (hv : ∀ z ∈ P, bands B d z.1 = v)
    (hne : P.Nonempty) (hD : log D ≤ B) :
    ∃ R : ℕ, ∃ U ⊆ P, 0 < R ∧ log R ≤ 11*B ∧
      (∀ z ∈ U, z.1 ∣ R) ∧
      energy A ξ P ≤ (80*exp 1*d/B)^d * exp (height v) * energy A ξ U := by
  obtain ⟨R,U,hU,hR,hr,hdiv,he⟩ := samples A ξ hB hd hs hv hne univ
  obtain ⟨z,hz⟩ := hne
  have hd0 : (d:ℝ) ≠ 0 := by positivity
  have hh := large_card (hs z hz)
  obtain ⟨hq,hle,_⟩ := mem_fractions.mp (hs z hz).1
  have hq0 : 0 < z.1 := by omega
  have ht := (hs z hz).2.1
  have ht0 : t ≠ 0 := ht ▸ (star_full _).1
  have ht' : (t:ℝ) ≤ D := ht ▸ (Nat.cast_le.mpr (star_le (hs z hz).1)).trans hle
  have hlog := (log_le_log (by positivity : 0 < (z.1:ℝ)) hle).trans hD
  have hlow := height_lower hB hh
  have hhigh := (height_upper hB hh hq0).trans hlog
  rw [hv z hz] at hlow hhigh
  have hpos := first_pos ht0 B
  refine ⟨firstModulus t B * R,U,hU,Nat.mul_pos hpos hR,?_,?_,?_⟩
  · have hf : log (firstModulus t B) ≤ 5*B := by
      rw [firstModulus,Nat.cast_mul,log_mul (by positivity) (by exact_mod_cast
        (prod_pos (s:=smallPrimes B) (f:=fun p => p^2)
          (fun p hp => pow_pos (mem_smallPrimes.mp hp).1.pos _)).ne'),
        Nat.cast_prod,log_prod (fun p hp => by have := (mem_smallPrimes.mp hp).1.pos; positivity)]
      simp_rw [Nat.cast_pow,log_pow,Nat.cast_ofNat,← mul_sum]
      linarith [(log_le_log (by positivity : 0 < (t:ℝ)) ht').trans hD,
        log_primes ((exp_pos _).le.trans hB)]
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,mul_div_cancel₀ _ hd0] at hr
    unfold height at hlow hhigh
    linarith
  · intro x hx
    obtain ⟨hf,hstar,_⟩ := hs x (hU hx)
    obtain ⟨hx',_⟩ := mem_fractions.mp hf
    have h := divide (q:=x.1) (by omega) B
    rw [hstar,secondModulus,← prod_largeAt (large_card (hs x (hU hx))) (fun p => p^2)] at h
    exact h.trans (mul_dvd_mul (dvd_refl _) (hdiv x hx))
  · simpa only [factor,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      height,exp_sum] using he

end GroupIntersective.Sparse
