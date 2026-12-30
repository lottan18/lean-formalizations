import GroupIntersective.RiceOrdinary
import GroupIntersective.RiceSieve
import GroupIntersective.RiceScale

/-! # Rational approximation on the scales needed in Section 8

We need only N between X^α and X and the auxiliary index at most Z.
On this range we prove simultaneous upper bounds X^η and X^η/Nᵏ.
The small positive exponent η can be chosen after the constants.
-/
noncomputable section
namespace GroupIntersective.Rice
open Real Polynomial Filter GroupIntersective.Sieve

theorem lemma_8_2 {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ ε α η : ℝ, 0 < ε → 0 < α → 0 < η →
      ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (N θ δ : ℝ), 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
        X^α ≤ N → N ≤ X → 1 ≤ ((auxiliary hi ℓ).leadingCoeff:ℝ) →
        δ*N ≤ ‖weylSum (auxiliary hi ℓ) (sieveCutoff X) N θ‖ →
        4*E*(logWeight h.natDegree X * exp (-F ε X)) ≤ δ →
        Approximable h.natDegree N θ (X^η) := by
  obtain ⟨C,B,hC,hB,hphase⟩ := sifted_phase hi hk
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro ε α η he hα hη
  obtain ⟨ρ,hρ,hρα,hweyl⟩ := ordinary hk hα hη
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually_ge_atTop 1,
    (bMax_slow h he) ρ hρ,weylCutoff_small he hρ hB 5,hweyl]
    with X hx hlog hb hcost hw
  intro ℓ N θ δ hℓ hle hn hnx hb1 hsum hδ
  let f := auxiliary hi ℓ
  have hx0 : 0 < X := by linarith
  have hN : 0 < N := (show 0 < X^α by positivity).trans_le hn
  have hb' : 0 < f.leadingCoeff := by
    exact_mod_cast (show (0:ℝ) < (auxiliary hi ℓ).leadingCoeff by linarith)
  rcases hw N θ f hn hnx (auxiliary_degree hi hℓ) hb' ((b_le hi hk hℓ hle).trans hb.2)
      with hgood|ht
  · exact hgood
  obtain ⟨s,hs,hD,he',hs'⟩ := scales he hlog
  have hL : 1 ≤ N / X^ρ := (one_le_div (by positivity)).mpr
    ((rpow_le_rpow_of_exponent_le hx.le hρα).trans hn)
  have hu := hsum.trans (hphase ℓ hℓ N θ _ (sieveCutoff X) _ s hN (exp_pos _) hL hD hs he' ht)
  have hu' : δ*N ≤ C * (exp (-F ε X) * N + exp (-F ε X) * N) :=
    hu.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hs' hN.le) (scale_cost he hlog hx hN hcost)) hC.le)
  have hl : 1 ≤ logWeight h.natDegree X := one_le_rpow hlog (by positivity)
  have hlo : 4*C*exp (-F ε X) ≤ δ := by
    apply le_trans _ hδ
    apply mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) _
      (exp_pos _).le (by positivity)
    exact le_mul_of_one_le_left (exp_pos _).le hl
  have hp : 0 < C * exp (-F ε X) * N := by positivity
  exfalso
  linarith only [hp,hu',mul_le_mul_of_nonneg_right hlo hN.le]

end GroupIntersective.Rice
