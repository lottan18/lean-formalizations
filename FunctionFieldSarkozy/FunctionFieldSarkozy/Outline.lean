import FunctionFieldSarkozy.Arcs

/-! §5. The upper-bound deduction with the three remaining analytic estimates
as explicit premises. Here L denotes the paper's q^L. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N D : ℕ} {L : ℝ}

def Proposition51 (K : Type*) [Field K] [Fintype K] (N : ℕ) (L : ℝ) : Prop :=
  ∀ χ : AddChar K[X] ℂ,
    ‖fourier N (weight N - proxy N) χ‖ ≤ (Fintype.card K:ℝ)^N/(2*L)

def Proposition52 (K : Type*) [Field K] [Fintype K] (N D : ℕ) (L : ℝ) : Prop :=
  ∀ χ : AddChar K[X] ℂ, (Fintype.card K:ℝ)^N/(2*L) < |(fourier N (proxy N) χ).re| →
    ∃ ρ, OnArc N D χ ρ

def Proposition54 (K : Type*) [Field K] [Fintype K] (N D : ℕ) (L : ℝ) : Prop :=
  ∀ ρ : AddChar K[X] ℂ, Small D ρ → ‖betaTrunc N ρ - (beta (N/4) ρ:ℂ)‖ ≤ 1/(10*L)

/-- The exact box has q^(N+1) elements. Keep the factor q until the
small parameter is adjusted, so the comparison also holds when q > 5. -/
theorem proposition_5_5 {χ ρ : AddChar K[X] ℂ} (hL : 0 < L)
    (hd : N/4 + N/12 + N/12 + D + 1 < N)
    (h₄ : Proposition54 K N D L) (ha : OnArc N D χ ρ) :
    |(fourier N (proxy N) χ).re - beta (N/4) ρ * (plain N (ρ*χ)).re| ≤
      (Fintype.card K:ℝ)^(N+1)/(10*L) := by
  have hr : Small D ρ := by
    obtain ⟨r,h₀,h₁,h₂,_⟩ := ha
    exact ⟨r,h₀,h₁,h₂⟩
  rw [proposition_5_3 hd ha,← Complex.re_ofReal_mul,← Complex.sub_re,← sub_mul]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  calc
    _ ≤ 1/(10*L) * (Fintype.card K:ℝ)^(N+1) := by gcongr; exact h₄ ρ hr; exact plain_le _ _
    _ = _ := by ring

theorem proxy_bounds (hL : 0 < L) (hd : N/4 + N/12 + N/12 + D + 1 < N)
    (h₂ : Proposition52 K N D L) (h₄ : Proposition54 K N D L) :
    let q := (Fintype.card K:ℝ)
    (∀ χ : AddChar K[X] ℂ, -(q^(N+1)/(2*L)) ≤ (fourier N (proxy N) χ).re) ∧
      q^(N+1)-q^(N+1)/(2*L) ≤ (fourier N (proxy N) (1 : AddChar K[X] ℂ)).re := by
  let q := (Fintype.card K:ℝ)
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  have hc : q^(N+1)/(10*L) ≤ q^(N+1)/(2*L) := by gcongr; linarith
  constructor
  · intro χ
    by_cases hb : q^N/(2*L) < |(fourier N (proxy N) χ).re|
    · obtain ⟨ρ,ha⟩ := h₂ χ hb
      have hh := (abs_le.mp (proposition_5_5 hL hd h₄ ha)).1
      have hp := mul_nonneg (beta_nonneg (N/4) ρ) (plain_nonneg N (ρ*χ))
      change -(q^(N+1)/(2*L)) ≤ _
      change -(q^(N+1)/(10*L)) ≤ _ at hh
      linarith
    · exact (neg_le_neg (show q^N/(2*L) ≤ q^(N+1)/(2*L) by gcongr; omega)).trans
        (abs_le.mp (le_of_not_gt hb)).1
  · have hh := (abs_le.mp (proposition_5_5 hL hd h₄ (zero_arc N D))).1
    rw [one_mul,plain_one,← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.ofReal_re] at hh
    have h := mul_le_mul_of_nonneg_right (beta_one K (N/4)) (show 0 ≤ q^(N+1) by positivity)
    unfold q at *
    linarith

theorem transfer (hL : 0 < L) (hd : N/4 + N/12 + N/12 + D + 1 < N)
    (h₁ : Proposition51 K N L) (h₂ : Proposition52 K N D L) (h₄ : Proposition54 K N D L) :
    let q := (Fintype.card K:ℝ)
    (∀ χ : AddChar K[X] ℂ, -(q^(N+1)/L) ≤ (fourier N (weight N) χ).re) ∧
      q^(N+1)-q^(N+1)/L ≤ (fourier N (weight N) (1 : AddChar K[X] ℂ)).re := by
  let q := (Fintype.card K:ℝ)
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  obtain ⟨ht,hz⟩ := proxy_bounds hL hd h₂ h₄
  have he (χ : AddChar K[X] ℂ) :
      -(q^(N+1)/(2*L)) ≤ (fourier N (weight N) χ).re - (fourier N (proxy N) χ).re := by
    have hh := (Complex.abs_re_le_norm _).trans (h₁ χ)
    have ee : fourier N (weight N - proxy N) χ =
        fourier N (weight N) χ - fourier N (proxy N) χ := by
      simp only [fourier,Pi.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
    rw [ee,Complex.sub_re] at hh
    apply (abs_le.mp (hh.trans (show q^N/(2*L) ≤ q^(N+1)/(2*L) by gcongr; omega))).1
  have hr : q^(N+1)/L = 2*(q^(N+1)/(2*L)) := by ring
  unfold q at *
  constructor
  · intro χ
    linarith [he χ,ht χ]
  · linarith [he 1]

end
end FunctionFieldSarkozy.Paper
