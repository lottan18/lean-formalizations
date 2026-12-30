import GroupIntersective.RiceTwist
import GroupIntersective.RiceReduction

/-! # A uniform power saving away from the rational approximants of §8 -/
noncomputable section
namespace GroupIntersective.Rice
open Real Polynomial Finset Filter CircleMethod

theorem ordinary {k : ℕ} (hk : 2 ≤ k) {α η : ℝ} (hα : 0 < α) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ α ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (N θ : ℝ) (f : ℤ[X]), X^α ≤ N → N ≤ X → f.natDegree = k →
        0 < f.leadingCoeff → (f.leadingCoeff:ℝ) ≤ X^ρ →
        Approximable k N θ (X^η) ∨ Twists f N θ (N/X^ρ) := by
  let K : ℕ := 2^(k-1)
  have hK : 0 < K := by unfold K; positivity
  let A := min α η / 2
  have hA : 0 < A := by unfold A; positivity
  let ρ := A/(2*K+1)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr : (2*(K:ℝ)+1)*ρ = A := mul_div_cancel₀ _ (by positivity)
  have hr' : ρ ≤ A := div_le_self hA.le (by linarith [show (0:ℝ) ≤ K by positivity])
  have ha : A+A ≤ α := by unfold A; linarith [min_le_left α η]
  have hb : A+A ≤ η := by unfold A; linarith [min_le_right α η]
  obtain ⟨C,hC,HW⟩ := weyl_arbitrary_lower hk hρ
  refine ⟨ρ,hρ,by linarith,?_⟩
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop hρ).eventually_ge_atTop (3*C),
    (tendsto_rpow_atTop hA).eventually_ge_atTop ((2:ℝ)^k)] with X hx hc ht
  intro N θ f hn hn' hd hlead hlead'
  let T := X^A
  have hx0 : 0 < X := by linarith
  have ht0 : 0 < T := by positivity
  have ht2 : 2 ≤ T := le_trans (le_self_pow₀ (by norm_num) (show k ≠ 0 by omega)) ht
  have htt : T*T ≤ X^η := by
    unfold T
    rw [← Real.rpow_add hx0]
    exact rpow_le_rpow_of_exponent_le hx.le hb
  have htN : T*T ≤ N := by
    unfold T
    rw [← Real.rpow_add hx0]
    exact (rpow_le_rpow_of_exponent_le hx.le ha).trans hn
  have hN : 2 ≤ N := by nlinarith
  have hN0 : 0 < N := by linarith
  let P := ⌊N⌋₊
  have hNP : N ≤ 2*(P:ℝ) := by unfold P; linarith [Nat.lt_floor_add_one N]
  have hP : 1 ≤ P := Nat.le_floor (by norm_num; linarith)
  have hPX : (P:ℝ) ≤ X := (Nat.floor_le hN0.le).trans hn'
  have hTP : T ≤ P := by nlinarith
  have hp : (0:ℝ) < P := by linarith
  have hpk : T ≤ (P:ℝ)^k := hTP.trans (le_self_pow₀ (by linarith) (by omega))
  let Q := (P:ℝ)^k / T
  have hQ : 1 ≤ Q := (one_le_div ht0).mpr hpk
  obtain ⟨q,a,hq,hqQ,hcop,happ,herr⟩ := dirichlet hQ (θ * f.leadingCoeff)
  rcases le_total (q:ℝ) T with hq'|hq'
  · exact Or.inl (transfer hq hlead hP hN0 hNP ht0 htt ht hq'
      (hlead'.trans (rpow_le_rpow_of_exponent_le hx.le hr')) herr)
  right
  intro ξ
  have hqk : q ≤ P^k := by
    exact_mod_cast (hqQ.trans (div_le_self (by positivity) (show 1 ≤ T by linarith)))
  rw [twist_eq,← Int.natCast_floor_eq_floor hN0.le]
  have h := HW P q a _ _ (lower hk hd θ ξ) hP hq hqk hcop (by rw [one_div]; exact happ.le)
  have hT : X^((2*(K:ℝ)+1)*ρ) = T := by rw [hr]
  exact (saving hK hx.le hC hc hρ hP hPX (hT.le.trans hTP)
    (hT.le.trans hq') (by rw [hT]; exact hqQ) h).trans
      (div_le_div_of_nonneg_right (Nat.floor_le hN0.le) (by positivity))

end GroupIntersective.Rice
