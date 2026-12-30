import FunctionFieldSarkozy.Divisor

/-! §7. Dirichlet approximation at the half-degree scale and Proposition 7.2.
The character ρ is the negative of b/r. Thus ρ χ is the error character. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N : ℕ}

structure Approximation (N : ℕ) (χ ρ : AddChar K[X] ℂ) (r : K[X]) : Prop where
  reduced : Denominator ρ r
  degree : r.natDegree ≤ N/2
  error : ∀ f : K[X], f.natDegree < N/2 + r.natDegree → (ρ*χ) f = 1

theorem approximation (hN : 2 ≤ N) (χ : AddChar K[X] ℂ) :
    ∃ ρ r, Approximation N χ ρ r := by
  obtain ⟨ρ,s,hs,hd,hρ,hη⟩ := lemma_3_6 (by omega : 0 < N/2) χ
  obtain ⟨r,hr,hrd⟩ := denominator_exists (show Small (N/2) ρ from ⟨s,hs,hd,hρ⟩)
  have he := natDegree_le_of_dvd ((hr.2 s).mp hρ) hs
  exact ⟨ρ,r,hr,hrd,fun f hf => hη f (by omega)⟩

theorem lambda_major {χ ρ : AddChar K[X] ℂ} {r : K[X]} (hN : 12 ≤ N)
    (ha : Approximation N χ ρ r) :
    fourier N (truncated aLambda (N/4)) χ =
      (if r.natDegree ≤ N/4 then (muOverPhi r:ℂ) else 0) * plain N (ρ*χ) := by
  let D := N/2
  have hr := ha.degree
  have hd : N/4 + D + 1 < N := by unfold D; omega
  have harc : OnArc N D χ ρ := by
    refine ⟨r,ha.reduced.1.ne_zero,by unfold D; omega,(ha.reduced.2 _).mpr (dvd_refl _),?_⟩
    intro f hf
    apply ha.error
    unfold D at hf
    omega
  have he : (if r.natDegree ≤ N/4 then (muOverPhi r:ℂ) else 0) =
      (lambdaCoefficient (N/4) ρ:ℂ) := by
    rw [lambdaCoefficient_eq ha.reduced]
    split <;> simp
  rw [he,fourier,lambdaCoefficient]
  simp only [truncated_expansion,Complex.ofReal_sum,apply_ite Complex.ofReal,
    Complex.ofReal_zero,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [mul_assoc,← mul_sum,← AddChar.mul_apply]
  change (alpha aLambda v:ℂ) * plain N (combined v * χ) = _
  split
  · next hv => rw [hv]
  next hv =>
    by_cases hc : alpha aLambda v = 0
    · simp [hc]
    have hn : ¬trivialOn N (combined v * χ) := fun h =>
      hv (arc_separation hd harc (small_combined hc) h)
    rw [lemma_3_7,if_neg hn,mul_zero,zero_mul]

theorem proposition_7_2 (K : Type*) [Field K] [Fintype K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (χ ρ : AddChar K[X] ℂ) (r : K[X]), Approximation N χ ρ r →
      ‖fourier N (truncated aLambda (N/4)) χ - (muOverPhi r:ℂ)*plain N (ρ*χ)‖ ≤
        (Fintype.card K:ℝ)^((N:ℝ)*(3/4+ε)) := by
  let q := (Fintype.card K:ℝ)
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  have hp : 0 < q := by linarith
  let C := (J K ⌈1/ε⌉₊:ℝ)
  filter_upwards [eventually_ge_atTop 12,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*(C+1)/ε)] with N hN hC
  intro χ ρ r ha
  rw [lambda_major hN ha]
  split
  · rw [sub_self,norm_zero]; positivity
  next hd =>
    rw [zero_mul,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (plain_le N (ρ*χ)) (abs_nonneg _)).trans
    have he := muOverPhi_bound ha.reduced.1 hε
    have hh : 0 < q^r.natDegree := by positivity
    apply le_of_mul_le_mul_right _ hh
    have hd' : (N:ℝ) < 4*r.natDegree := by exact_mod_cast (show N < 4*r.natDegree by omega)
    have hr : 2*(r.natDegree:ℝ) ≤ N := by
      have := ha.degree
      exact_mod_cast (show 2*r.natDegree ≤ N by omega)
    calc
      _ = (|muOverPhi r| * q^r.natDegree)*q^(N+1) := by unfold q; ring
      _ ≤ q^(C+ε*r.natDegree)*q^(N+1) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ q^((N:ℝ)*(3/4+ε))*q^r.natDegree := by
        rw [← rpow_natCast q (N+1),← rpow_natCast q r.natDegree,← rpow_add hp,← rpow_add hp]
        push_cast
        apply rpow_le_rpow_of_exponent_le hq
        linarith [(div_le_iff₀ hε).mp hC,mul_le_mul_of_nonneg_left hr hε.le]

end
end FunctionFieldSarkozy.Paper
