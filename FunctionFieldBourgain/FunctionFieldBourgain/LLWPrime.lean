import FunctionFieldBourgain.LLWFactors

/-! # The prime polynomial estimate used in (3.5)
The squarefree polynomial X^(q^M)−X accounts for the full degree q^M.
Irreducibles of proper divisor degree and factors of g are discarded. -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset Filter
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] {g l : F[X]} {M k : ℕ}

theorem prime_degree_lower (hM : 0 < M) (hg : g ≠ 0) (hd : g.natDegree ≤ k*M) :
    (Fintype.card F)^M ≤
      ((primePool M g).card + ((Fintype.card F)^(M/2+1) + k*M)) * M := by
  let h : F[X] := X^(Fintype.card F)^M - X
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hn : h ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero F hM.ne' hq
  have he : h.natDegree = (Fintype.card F)^M :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq F hM.ne' hq
  have hs : Squarefree h := by
    apply Separable.squarefree
    rw [separable_def]
    have hder : derivative h = -1 := by
      simp [h,derivative_X_pow,Nat.cast_card_eq_zero,zero_pow hM.ne']
    rw [hder]
    exact ⟨0,-1,by ring⟩
  have hdv (l) (hl : l ∈ factors h) : l.natDegree ∣ M := by
    obtain ⟨hi,_,hd⟩ := (mem_factors hn).mp hl
    apply hi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
    rwa [Nat.card_eq_fintype_card]
  have hsub : factors h ⊆ primePool M g ∪ (ball F (M/2+1) ∪ factors g) := by
    intro l hl
    obtain ⟨hi,hm,hd⟩ := (mem_factors hn).mp hl
    by_cases ht : l.natDegree = M
    · by_cases hlg : l ∣ g
      · exact mem_union_right _ (mem_union_right _ ((mem_factors hg).mpr ⟨hi,hm,hlg⟩))
      · refine mem_union_left _ (mem_filter.mpr ⟨?_,hm,ht,hi,hi.coprime_iff_not_dvd.mpr hlg⟩)
        exact mem_ball.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
          (show l.natDegree < M+1 by omega)))
    · have ht' : l.natDegree ≤ M/2 := by
        obtain ⟨a,ha⟩ := hdv l hl
        have ha' : 2 ≤ a := by
          by_contra! hh
          interval_cases a
          · rw [mul_zero] at ha
            exact hM.ne' ha
          · rw [mul_one] at ha
            exact ht ha.symm
        exact (Nat.le_div_iff_mul_le (by decide)).mpr ((Nat.mul_le_mul_left _ ha').trans_eq ha.symm)
      exact mem_union_right _ (mem_union_left _ (mem_ball.mpr (degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (show l.natDegree < M/2+1 by omega)))))
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add (card_ball (F:=F) _).le ((factor_card hg).trans hd))) _))
  rw [← he,← degree_sum_eq hn hs]
  refine (sum_le_sum (g:=fun _ => M) (fun l hl => Nat.le_of_dvd hM (hdv l hl))).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

theorem prime_error {q : ℝ} (hq : 1 < q) (k : ℕ) :
    ∀ᶠ M : ℕ in atTop, 2*(q^(M/2+1) + k*(M:ℝ))*M ≤ q^M := by
  have hq' := zero_lt_one.trans hq
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2
    (Real.one_lt_rpow hq (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [ht.eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < 1/(2*(q+k)))),eventually_ge_atTop 1] with M h hM
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,
    ← Real.rpow_mul_natCast hq'.le] at h
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hhalf : ((M/2:ℕ):ℝ) ≤ 1/2*(M:ℝ) := by
    have hh : ((M/2:ℕ):ℝ)*2 ≤ M := by exact_mod_cast Nat.div_mul_le_self M 2
    linarith
  let x := q^((1:ℝ)/2*M)
  have hx : 1 ≤ x := Real.one_le_rpow hq.le (by positivity)
  have hqM : q^(M/2) ≤ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq.le hhalf
  calc
    _ ≤ 2*(x*q*(M:ℝ)+k*(M:ℝ)*x)*M := by
      rw [pow_succ]
      gcongr 2*(?_+?_)*(M:ℝ)
      · exact (mul_le_mul_of_nonneg_right hqM hq'.le).trans
          (le_mul_of_one_le_right (by positivity) hM')
      · exact le_mul_of_one_le_right (by positivity) hx
    _ = ((M:ℝ)^2 * (2*(q+k)))*x := by ring
    _ ≤ x*x := mul_le_mul_of_nonneg_right h.le (by positivity)
    _ = q^M := by
      dsimp [x]
      rw [← Real.rpow_add hq',← Real.rpow_natCast q M]
      congr 1
      ring

theorem prime_count (F : Type*) [Field F] [Fintype F] : PrimeCount F := by
  intro k _
  have hq : 1 < (Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
  filter_upwards [prime_error hq k,eventually_gt_atTop 0] with M h hM
  intro g hg hd
  have hl := prime_degree_lower hM hg.ne_zero hd
  have he : (Fintype.card F:ℝ)^M ≤
      ((primePool M g).card + ((Fintype.card F:ℝ)^(M/2+1) + k*M)) * M := by exact_mod_cast hl
  apply (div_le_iff₀ (by positivity : 0 < 2*(M:ℝ))).mpr
  linarith

end FunctionFieldBourgain.LLWProof
