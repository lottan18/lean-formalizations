import GroupIntersective.Iteration

/-! Closing the induction in Section 5. -/
noncomputable section
open Real Polynomial Filter Finset
namespace GroupIntersective

theorem density_bound_of_scheme {h : ℤ[X]} {hi : IsIntersective h} {ε : ℝ}
    (hk : 2 ≤ h.natDegree) (hpos : ∀ n : ℤ, 0 < n → 0 < h.eval n)
    (he : 0 < ε) (hinc : Proposition_5_1 hi ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      ∀ A : Finset ℤ, A ⊆ box X → Avoids h ↑A → density A X ≤ exp (-c * F ε X) := by
  obtain ⟨K,hs⟩ := hinc
  obtain ⟨c,hc,hc',hcost,hr⟩ := K.choose_c
  obtain ⟨X₀,hcap⟩ := eventually_atTop.mp (eventual_density_cap hi hk hpos he)
  have ht : Tendsto (fun X : ℝ => exp (log X / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually_ge_atTop 2,
    ht.eventually_ge_atTop K.C,ht.eventually_ge_atTop X₀] with X hx hX hC hlarge
  intro A hA hfree
  by_contra! hbad
  let a := density A X
  have ha : 0 < a := (exp_pos _).trans hbad
  have H : Start K ε c (log X) a := ⟨he,hc,hc',hcost,hr,hX,ha,hbad⟩
  have iter (i : ℕ) : Nonempty (Stage hi K ε c (log X) a i) := by
    induction i with
    | zero =>
      refine ⟨⟨X,1,A,hx,one_pos,hA,by simpa using hfree,le_rfl,hbad,?_,?_,?_⟩⟩ <;>
        simp [Start.budget,a]
    | succ i ih =>
      obtain ⟨S⟩ := ih
      exact advance H hs hC (fun X hX => hcap X (hlarge.trans hX)) S
  -- Equation (5.6). The density is at most one, so the number of
  -- steps cannot exceed log(1/a)/gain.
  obtain ⟨i,hi⟩ := exists_nat_gt (-log a / K.gain)
  obtain ⟨S⟩ := iter i
  have ht := log_nonpos ((exp_pos _).trans S.large).le (density_le_one S.hx S.hA)
  have hne := (div_lt_iff₀ K.gain_pos).mp hi
  linarith only [S.steps,ht,hne]

/-- The exponent ε is fixed at the start, strictly before the density
increment constants are chosen. -/
theorem choose_epsilon {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ μ < exponent ε := by
  refine ⟨(1-2*μ)/4,by linarith,?_⟩
  unfold exponent
  rw [lt_div_iff₀ (by linarith : 0 < 2 + 2 * ((1 - 2 * μ)/4))]
  nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - 2*μ) (by linarith : (0:ℝ) < 2-μ)]

theorem finset_bound_of_scheme {h : ℤ[X]} {hi : IsIntersective h} {μ : ℝ}
    (hk : 2 ≤ h.natDegree) (hpos : ∀ n : ℤ, 0 < n → 0 < h.eval n)
    (hμ : 0 < μ) (hμ' : μ < 1/2) (hinc : ∀ ε : ℝ, 0 < ε → Proposition_5_1 hi ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ A : Finset ℤ, A ⊆ box X →
      Avoids h ↑A → (A.card:ℝ) ≤ X * exp (-c * (log X)^μ) := by
  obtain ⟨ε,he,hε⟩ := choose_epsilon hμ hμ'
  obtain ⟨c,hc,hb⟩ := density_bound_of_scheme hk hpos he (hinc ε he)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually_ge_atTop 1,hb]
    with X hx hX hA
  intro A ha hf
  rw [← div_le_iff₀' hx]
  exact (hA A ha hf).trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (rpow_le_rpow_of_exponent_le hX hε.le) (by linarith)))

end GroupIntersective
