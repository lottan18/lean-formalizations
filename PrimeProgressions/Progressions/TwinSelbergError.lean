import Progressions.SelbergVector
import Progressions.TwinSelbergExpand
import Progressions.TwinLocal

/-! # The site-dependent scalar estimate in the generalized twin paper

Use the prime-by-prime equality of local densities to apply the same
divisor sum as for the prime lattice, with shifts Whᵢ+bᵢ. The cyclic
endpoint estimate is imposed on the original displacements hᵢ only.
-/

open Finset Real PrimeLattice.IndependentBases PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Selberg

variable {α : Type} [Fintype α] {χ : ℝ → ℝ} {W N k B : ℕ} {R C : ℝ}
  {D : α → ℕ × ℕ} {b : α → ℕ}

theorem site_common_error [NeZero N] (hd : SquarefreeTuple D)
    (hb : ∀ i, Nat.Coprime W (b i)) (h : α → ℤ) :
    |siteFrequency N W b h D - density W 1 (siteShifts W b h) D| ≤ modulus D / (N:ℝ) := by
  have he : density W 1 (siteShifts W b h) D =
      ∏ p ∈ (modulus D).primeFactors, siteDensity W b h p (active D p) :=
    prod_congr rfl fun p hp => (siteDensity_eq hb h (Nat.mem_primeFactors.mp hp).1 _).symm
  rw [he]
  exact site_density_error hd W b h

theorem site_summand_le [NeZero N] (hR : 0 ≤ R) (hC : ∀ x, |χ x| ≤ C)
    (hb : ∀ i, Nat.Coprime W (b i)) (h : α → ℤ) (hd : D ∈ tuples α R) :
    |multiplier χ R D * (siteFrequency N W b h D - density W 1 (siteShifts W b h) D)| ≤
      C^(2*Fintype.card α) * (R^(2*Fintype.card α) / N) := by
  have hc := (abs_nonneg _).trans (hC 0)
  by_cases hm : multiplier χ R D = 0
  · rw [hm,zero_mul,abs_zero]; positivity
  rw [abs_mul]
  exact mul_le_mul (multiplier_le hC _) ((site_common_error (squarefree_of_multiplier hm)
    hb h).trans (div_le_div_of_nonneg_right (modulus_le hR hd) (Nat.cast_nonneg _)))
    (abs_nonneg _) (by positivity)

theorem site_interval_error_bound [NeZero N] (hχ : Cutoff χ) (hC : ∀ x, |χ x| ≤ C)
    (hR : 1 < R) (hw : 1 < W) (hb : ∀ i, Nat.Coprime W (b i)) (h : α → ℤ) :
    |siteInterval N χ W b R h - main χ W 1 R (siteShifts W b h)| ≤
      R^(5*Fintype.card α) * C^(2*Fintype.card α) / N := by
  have hc := (abs_nonneg _).trans (hC 0)
  have hr := zero_lt_one.trans hR
  rw [site_expand_interval hχ hR hw hb, main,← mul_sub,abs_mul,abs_pow,← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (scale_le (by omega) hR) _)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hd => site_summand_le hr.le hC hb h hd))
    (abs_nonneg _) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (card_le hr.le α)
    (by positivity)) (by positivity)).trans
  rw [pow_mul,pow_mul]
  ring_nf
  exact le_rfl

theorem site_endpoint [NeZero N] (hχ : Cutoff χ) (hC : ∀ x, |χ x| ≤ C) (hR : 1 < R)
    (hw : 0 < W) (b : α → ℕ) {h : α → ℤ} (hh : ∀ i, |h i| ≤ (B:ℤ)) :
    |siteCyclic N χ W b R h - siteInterval N χ W b R h| ≤
      4*B*(R^(3*Fintype.card α) * C^(2*Fintype.card α)) / N := by
  have hc := (abs_nonneg _).trans (hC 0)
  have hr := zero_lt_one.trans hR
  refine Twins.TwinForms.interval_error (N := N)
    (fun x => ∏ i, localWeight χ W R (W * (x + (h i : ZMod N)).val + b i))
    (fun x => ∏ i, localWeight χ W R (argument W (b i) (h i) x.val).natAbs) B (by positivity)
    (fun x => pointwise_le hχ hC hR hw (fun i => W*(x+(h i : ZMod N)).val+b i))
    (fun x => pointwise_le hχ hC hR hw (fun i => (argument W (b i) (h i) x.val).natAbs)) ?_
  intro x hlo hhi
  apply prod_congr rfl
  intro i _
  rw [argument,← unwrap x _ (hh i) hlo hhi,← Int.natCast_mul,
    ← Int.natCast_add,Int.natAbs_natCast]

theorem site_cyclic_error [NeZero N] (hχ : Cutoff χ) (hC : ∀ x, |χ x| ≤ C) (hc : 1 ≤ C)
    (hR : 1 < R) (hw : 1 < W) (hb : ∀ i, Nat.Coprime W (b i)) {h : α → ℤ}
    (hh : ∀ i, |h i| ≤ (N.sqrt:ℤ)) (hk : Fintype.card α ≤ k)
    (hs : R^(10*k+2) ≤ N) :
    |siteCyclic N χ W b R h - main χ W 1 R (siteShifts W b h)| ≤ 5*C^(2*k)/R := by
  have hr := zero_lt_one.trans hR
  have hc' := zero_lt_one.trans_le hc
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hd : C^(2*Fintype.card α) ≤ C^(2*k) := pow_le_pow_right₀ hc (by omega)
  have hs₁ : R^(5*Fintype.card α) * R ≤ N := by
    rw [← pow_succ]
    exact (pow_le_pow_right₀ hR.le (by omega : 5*Fintype.card α+1 ≤ 10*k+2)).trans hs
  have hs₂ : (N.sqrt:ℝ) * (R^(3*Fintype.card α) * R) ≤ N := by
    have h1 : (N.sqrt:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    have h2 : (R^(3*Fintype.card α) * R)^2 ≤ N := by
      rw [← pow_succ,← pow_mul]
      exact (pow_le_pow_right₀ hR.le
        (by omega : (3*Fintype.card α+1)*2 ≤ 10*k+2)).trans hs
    nlinarith [sq_nonneg ((N.sqrt:ℝ) - R^(3*Fintype.card α) * R)]
  refine (abs_sub_le _ (siteInterval N χ W b R h) _).trans
    ((add_le_add (site_endpoint hχ hC hR (by omega) b hh)
      (site_interval_error_bound hχ hC hR hw hb h)).trans ?_)
  rw [← add_div,div_le_div_iff₀ hn hr]
  calc
    _ = (4 * (N.sqrt * (R^(3*Fintype.card α) * R)) + R^(5*Fintype.card α)*R) *
        C^(2*Fintype.card α) := by ring
    _ ≤ (4 * N + (N:ℝ)) * C^(2*k) := by gcongr
    _ = _ := by ring

end Progressions.Selberg
