import FunctionFieldSarkozy.TripleRows

/-! Extraction of the tail in equation (9.1). -/
namespace FunctionFieldSarkozy.Paper.Tail
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N R B : ℕ} {ρ : AddChar K[X] ℂ}

theorem extract {I : Type*} [Fintype I] (w : K[X] → ℝ) (c : I → ℂ) (θ : I → AddChar K[X] ℂ)
    (he : ∀ f, (w f:ℂ) = ∑ i, c i * θ i f)
    (h : ∀ i, c i ≠ 0 → Small B (θ i)) (hρ : Small N ρ) :
    fourier (B+N) w ρ⁻¹ =
      (∑ i, if θ i = ρ then c i else 0) * (Fintype.card K:ℂ)^(B+N+1) := by
  unfold fourier
  simp only [he,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc,← mul_sum,← AddChar.mul_apply]
  change c i * plain (B+N) (θ i * ρ⁻¹) = _
  split
  · next h => rw [h,mul_inv_cancel,plain_one]
  next hn =>
    by_cases hc : c i = 0
    · simp [hc]
    have ht : ¬trivialOn (B+N) (θ i*ρ⁻¹) := fun hh =>
      hn (mul_inv_eq_one.mp (small_trivial (small_mul (h i hc) (small_inv hρ)) hh))
    rw [lemma_3_7,if_neg ht,mul_zero,zero_mul]

omit [Fintype K] in
theorem raiseSmall {χ : AddChar K[X] ℂ} (h : Small B χ) (hb : B ≤ N) : Small N χ := by
  obtain ⟨r,hr,hd,h⟩ := h
  exact ⟨r,hr,hd.trans hb,h⟩

theorem small_full (v : LocalTuple K R) :
    Small (primorial K R).natDegree (combined v) :=
  ⟨_,(primorial_monic K R).ne_zero,le_rfl,
    ((denominator_combined v).2 _).mpr (modulus_dvd_primorial v)⟩

theorem small_row (v : Rows K R) :
    Small (3*(primorial K R).natDegree) (freq v) :=
  raiseSmall (small_mul (small_mul (small_full v.1) (small_full v.2.1))
    (small_full v.2.2)) (by omega)

theorem beta_rows (h : ringChar K ≠ 2) (R : ℕ) (hρ : Small N ρ) :
    (beta R ρ:ℂ) = ∑ v : Rows K R, if freq v = ρ then row v else 0 := by
  let B := 3*(primorial K R).natDegree
  have hc : (Fintype.card K:ℂ)^(B+N+1) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fintype.card_ne_zero (α:=K)))
  apply mul_right_cancel₀ hc
  have hh := extract (B:=B) (full R) (fun v : LocalTuple K R => (amplitude v:ℂ))
    combined (full_expansion h R) (fun v _ => raiseSmall (small_full v) (by unfold B; omega)) hρ
  rw [← extract (full R) row freq (full_rows R) (fun v _ => small_row v) hρ]
  simp only [beta,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero]
  exact hh.symm

theorem betaTrunc_rows (hρ : Small (N/12) ρ) :
    betaTrunc N ρ = ∑ v : Rows K (N/4),
      if freq v = ρ then (if inside N (mods v) then row v else 0) else 0 := by
  let B := 3*(primorial K (N/4)).natDegree + N
  have hc : (Fintype.card K:ℂ)^(B+N/12+1) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fintype.card_ne_zero (α:=K)))
  apply mul_right_cancel₀ hc
  have hh := extract (B:=B) (proxy N) coeff freq (proxy_expansion N)
    (fun _ h => raiseSmall (small_freq h) (by unfold B; omega)) hρ
  unfold betaTrunc
  rw [← hh]
  exact extract (proxy N) _ freq (proxy_rows N)
    (fun v _ => raiseSmall (small_row v) (by unfold B; omega)) hρ

def dropped (N : ℕ) (ρ : AddChar K[X] ℂ) :=
  univ.filter fun v : Rows K (N/4) => freq v = ρ ∧ ¬inside N (mods v)

theorem difference (h : ringChar K ≠ 2) (hρ : Small (N/12) ρ) :
    (beta (N/4) ρ:ℂ) - betaTrunc N ρ = ∑ v ∈ dropped N ρ, row v := by
  rw [beta_rows h _ hρ,betaTrunc_rows hρ,← sum_sub_distrib,dropped,sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases hc : freq v = ρ <;> by_cases hi : inside N (mods v) <;> simp [hc,hi]

end
end FunctionFieldSarkozy.Paper.Tail
