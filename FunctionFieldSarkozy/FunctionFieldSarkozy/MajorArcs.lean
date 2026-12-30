import FunctionFieldSarkozy.Dirichlet

/-! §8. How the coefficient bound forces a large proxy sum onto the major arcs. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N D : ℕ} {L : ℝ}

theorem proposition_5_2_of_coefficients (hN : 24 ≤ N) (hL : 0 < L)
    (h : ∀ ρ : AddChar K[X] ℂ, Small (5*N/12+1) ρ → ¬Small D ρ →
      ‖betaTrunc N ρ‖ ≤ 1/(2*(Fintype.card K:ℝ)*L)) :
    Proposition52 K N D L := by
  intro χ hh
  let B := 5*N/12+1
  let U := N-B-1
  have hd : N/4 + N/12 + N/12 + U + 1 < N := by unfold U B; omega
  obtain ⟨ρ,r,hr,hrB,hρ,hη⟩ := lemma_3_6 (by unfold B; omega : 0 < B) χ
  have hw : OnArc N U χ ρ := by
    refine ⟨r,hr,by unfold U B; unfold B at hrB; omega,hρ,?_⟩
    intro f hf
    apply hη
    unfold U B at *
    omega
  have hbig := hh.trans_le (Complex.abs_re_le_norm _)
  rw [proposition_5_3 hd hw,norm_mul] at hbig
  have hsmall : Small D ρ := by
    by_contra hn
    have hb := h ρ ⟨r,hr,hrB,hρ⟩ hn
    apply hbig.not_ge
    calc
      _ ≤ 1/(2*(Fintype.card K:ℝ)*L)*(Fintype.card K:ℝ)^(N+1) := by
        gcongr
        exact plain_le _ _
      _ = _ := by
        rw [pow_succ]
        have hq : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
        field_simp
  have ht : trivialOn N (ρ*χ) := by
    by_contra hn
    rw [lemma_3_7,if_neg hn,norm_zero,mul_zero] at hbig
    exact hbig.not_ge (by positivity)
  obtain ⟨s,hs,hsd,hsρ⟩ := hsmall
  exact ⟨ρ,s,hs,hsd,hsρ,fun f hf => ht f (by omega)⟩

/-- The consequence of Lemma 6.2 and the divisor bound used in §8.
It bounds every coefficient with denominator degree bigger than D. -/
def TripleCoefficientBound (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, ∀ ρ : AddChar K[X] ℂ,
    Small (5*N/12+1) ρ → ¬Small D ρ →
      ‖betaTrunc N ρ‖ ≤ (Fintype.card K:ℝ)^((N:ℝ)*ε) / (Fintype.card K:ℝ)^D

/-- Proposition 9.1 specialized to the three actual coefficients, with
the denominator and implied constant absorbed in the free exponent. -/
def TripleTailBound (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ ρ : AddChar K[X] ℂ, Small (N/12) ρ →
    ‖betaTrunc N ρ - (beta (N/4) ρ:ℂ)‖ ≤
      (Fintype.card K:ℝ)^((N:ℝ)*ε) / (Fintype.card K:ℝ)^((N:ℝ)/12)

theorem arcs_of_coefficients (hc : TripleCoefficientBound K) (ht : TripleTailBound K)
    {η : ℝ} (hη : 0 < η) (hη' : η < 1/12) :
    ∀ᶠ N : ℕ in atTop,
      let L := (Fintype.card K:ℝ)^((N:ℝ)*(1/12-η))
      ∃ D, N/4 + N/12 + N/12 + D + 1 < N ∧
        Proposition52 K N D L ∧ Proposition54 K N D L := by
  let q := (Fintype.card K:ℝ)
  have hq : 2 ≤ q := by unfold q; exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hp : 0 < q := by linarith
  have hq' : 1 ≤ q := by linarith
  filter_upwards [hc (η/4) (by positivity),ht (η/4) (by positivity),eventually_ge_atTop 24,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (12/η)] with N hb he hN hh
  let L := q^((N:ℝ)*(1/12-η))
  let D := ⌊(N:ℝ)*(1/12-η/2)⌋₊
  have hL : 0 < L := by unfold L; positivity
  have hηN := (div_le_iff₀ hη).mp hh
  have hd : D ≤ N/12 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have hh' : (D:ℝ) ≤ N*(1/12-η/2) := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    exact_mod_cast (show (D:ℝ)*12 ≤ N by linarith)
  refine ⟨D,by omega,proposition_5_2_of_coefficients hN hL ?_,?_⟩
  · intro ρ hr hn
    apply (hb D ρ hr hn).trans
    change q^((N:ℝ)*(η/4))/q^D ≤ 1/(2*q*L)
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ q^((N:ℝ)*(η/4)) * (q*q*L) := by gcongr
      _ = q^((N:ℝ)*(η/4)+(2+(N:ℝ)*(1/12-η))) := by
        rw [rpow_add hp,rpow_add hp,rpow_two,sq]
      _ ≤ _ := by
        rw [← rpow_natCast]
        apply rpow_le_rpow_of_exponent_le hq'
        have hh' : (N:ℝ)*(1/12-η/2) < (D:ℝ)+1 := Nat.lt_floor_add_one _
        linarith
  · intro ρ hr
    obtain ⟨r,hr0,hrd,hρ⟩ := hr
    apply (he ρ ⟨r,hr0,hrd.trans hd,hρ⟩).trans
    change q^((N:ℝ)*(η/4))/q^((N:ℝ)/12) ≤ 1/(10*L)
    have h10 : 10 ≤ q^(4:ℝ) := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast]
      exact le_trans (by norm_num : (10:ℝ) ≤ 2^4) (by gcongr)
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ q^((N:ℝ)*(η/4)) * (q^(4:ℝ)*L) := by gcongr
      _ = q^((N:ℝ)*(η/4)+(4+(N:ℝ)*(1/12-η))) := by rw [rpow_add hp,rpow_add hp]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hq' (by linarith)

end
end FunctionFieldSarkozy.Paper
