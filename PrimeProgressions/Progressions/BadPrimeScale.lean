import Progressions.BadPrimeFamily

/-! Uniform decay of the exponential error at the narrow scales. The
shortest permitted side is the square root of the parameter interval.
All coefficient, degree and system bounds are fixed before the limit. -/

open Finset Real PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BadPrime
open PrimeBounds

open Filter MvPolynomial
open scoped Topology
variable {ρ : ℝ} {n D k C N H h : ℕ}

theorem level_large (hρ : 0 < ρ) : Tendsto (level ρ) atTop atTop :=
  tendsto_nat_floor_atTop.comp <| Tendsto.const_mul_atTop hρ <|
    tendsto_log_atTop.comp <| tendsto_log_atTop.comp <|
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem correction_one (k C : ℕ) : Tendsto (correction k C) atTop (𝓝 1) := by
  have hl : Tendsto (fun w : ℕ => log w) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh := (tendsto_const_nhds (x := (k:ℝ))).mul
    ((tendsto_const_nhds (x := (C:ℝ) * log 4)).div_atTop hl)
  have he := Real.continuous_exp.continuousAt.tendsto.comp hh
  rw [mul_zero,Real.exp_zero] at he
  exact he

theorem estimate_zero {W : ℕ → ℕ} {Y : ℕ → ℝ} (hw : Tendsto W atTop atTop)
    (hy : Tendsto Y atTop (𝓝 0)) (n D C : ℕ) (hk : 0 < k) :
    Tendsto (fun X => estimate n D k C (W X) (Y X)) atTop (𝓝 0) := by
  have he := (correction_one k C).comp hw
  have ht := (tail_zero hk).comp hw
  have h := (he.sub (tendsto_const_nhds (x := (1:ℝ)))).add
    (he.mul ((tendsto_const_nhds (x := (2:ℝ)^n*D)).mul
      (ht.add ((tendsto_const_nhds (x := 2*factor k)).mul hy))))
  simp only [mul_zero,add_zero,sub_self] at h
  exact h

theorem estimate_mono {Y Y' : ℝ} (hy : Y ≤ Y') (w : ℕ) :
    estimate n D k C w Y ≤ estimate n D k C w Y' := by
  have hf := factor_nonneg k
  have he : 0 < correction k C w := exp_pos _
  unfold estimate
  gcongr

def ceiling (N : ℕ) := exp ((log N)^2)

theorem ceiling_two (hl : 2 ≤ log N) : 2 ≤ ceiling N := by
  unfold ceiling
  exact le_trans (by nlinarith : 2 ≤ (log N)^2+1) (Real.add_one_le_exp _)

/-- A fixed polylogarithm in log Z fits inside even the square root of
the parameter interval, with a spare factor log N. -/
theorem short_room (hl : 2 ≤ log N) (hh : 4*k + 4 ≤ h)
    (hH : (stepLimit h N).sqrt ≤ H) :
    0 < H ∧ (log (ceiling N))^k / H ≤ 1 / log N := by
  have hpos : 0 < log N := by linarith
  have h1 : 1 ≤ log N := by linarith
  have ht : stepLimit (2*k+2) N ≤ H := by
    apply le_trans _ hH
    rw [Nat.le_sqrt]
    apply Nat.le_floor
    rw [← sq,Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (by positivity : 0 ≤ log N ^ (2*k+2))) _).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1 (by omega)
  have hmain : log N^(2*k+1) ≤ (H:ℝ) := by
    apply le_trans _ (Nat.cast_le.mpr ht)
    have h₁ : 1 ≤ log N^(2*k+1) := one_le_pow₀ h1
    have h₂ := Nat.lt_floor_add_one (log N ^ (2*k+2))
    unfold stepLimit
    rw [show 2*k+2 = (2*k+1)+1 by rfl,pow_succ _ (2*k+1)] at h₂ ⊢
    nlinarith
  have hH' : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hmain
  refine ⟨by exact_mod_cast hH',?_⟩
  rw [ceiling,log_exp,← pow_mul,div_le_div_iff₀ hH' hpos,one_mul,← pow_succ]
  exact hmain

/-- A cutoff `R^(log R)` with `1 ≤ R ≤ N` is admissible. -/
theorem sieve_ceiling {R : ℝ} (hr : 1 ≤ R) (hn : R ≤ N) :
    R ^ (log R) ≤ ceiling N := by
  have hp := zero_lt_one.trans_le hr
  rw [ceiling,Real.rpow_def_of_pos hp,← sq]
  exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (log_nonneg hr)
    (log_le_log hp hn) _)

/-- A bound uniform over all the polynomial systems in Proposition 2.1
with the displayed size parameters, including unequal interval lengths.
The coefficient bound uses precisely the project's primorial. -/
theorem eventually_small (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (n J D C : ℕ) (hk : 0 < k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 4*k + 4 ≤ h →
    ∀ M : Fin n → ℕ, (∀ j, (stepLimit h (size ρ X)).sqrt ≤ M j) →
    ∀ {ι : Type} (U : Finset ι) (Q : ι → MvPolynomial (Fin n) ℤ)
      (a : Fin n → ℤ) (E : Values M → Finset ℕ) (b : ℝ), b ≤ k →
    Controlled Q U (level ρ X) J D C →
    Supported Q U a (level ρ X) (ceiling (size ρ X)) E →
    average (fun x => exp (b * mass (E x)) - 1) ≤ ε := by
  have hl : Tendsto (fun X => log (size ρ X)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (size_large hρ hρ'))
  have hy := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hl
  have he := estimate_zero (level_large hρ) hy n (J*D) (C*J) hk
  filter_upwards [(level_large hρ).eventually (eventually_gt_atTop 1),
    hl.eventually (eventually_ge_atTop 2),he.eventually (gt_mem_nhds hε)] with X hw hz hsmall
  intro h hh M hM ι U Q a E b hb hc hs
  have ⟨hH,hy'⟩ := short_room hz hh le_rfl
  exact (family_moment hk hb hw (ceiling_two hz) hH hM hc hs).trans
    ((estimate_mono hy' _).trans hsmall.le)

end Progressions.BadPrime

