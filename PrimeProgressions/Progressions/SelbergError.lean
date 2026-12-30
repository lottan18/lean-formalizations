import Progressions.SelbergExpand

/-! # Uniform scalar error in (2.6)

The divisor modulus and the number of pairs are each at most R^(2k).
A power saving therefore holds uniformly in every reduced residue class
and in every collection of k displacements bounded by √N.
-/

open Finset Real PrimeLattice.IndependentBases PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Selberg
open Twins.TwinForms

variable {α : Type} [Fintype α] {χ : ℝ → ℝ} {W b N k B : ℕ} {R C : ℝ}
  {D : α → ℕ × ℕ}

theorem scale_le (hw : 0 < W) (hR : 1 < R) : |scale W R| ≤ R := by
  have hw' : (0:ℝ) < W := by exact_mod_cast hw
  rw [abs_of_pos (scale_pos hw hR),scale,div_le_iff₀ hw',mul_comm R]
  exact mul_le_mul (by exact_mod_cast Nat.totient_le W) (log_le_self (zero_le_one.trans hR.le))
    (log_pos hR).le hw'.le

theorem coeff_le (hC : ∀ x, |χ x| ≤ C) (d : ℕ) : |coeff χ R d| ≤ C := by
  rw [coeff,abs_mul]
  have hμ : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
  exact (mul_le_mul hμ (hC _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem multiplier_le (hC : ∀ x, |χ x| ≤ C) (D : α → ℕ × ℕ) :
    |multiplier χ R D| ≤ C^(2*Fintype.card α) := by
  have hc := (abs_nonneg _).trans (hC 0)
  rw [multiplier,abs_prod,pow_mul,← card_univ,← prod_const]
  refine prod_le_prod (fun _ _ => abs_nonneg _) ?_
  intro i _
  rw [abs_mul,sq]
  exact mul_le_mul (coeff_le hC _) (coeff_le hC _) (abs_nonneg _) hc

theorem modulus_le (hR : 0 ≤ R) (hd : D ∈ tuples α R) :
    (modulus D:ℝ) ≤ R^(2*Fintype.card α) := by
  classical
  rw [modulus,Nat.cast_prod,pow_mul,← card_univ,← prod_const]
  refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) ?_
  intro i _
  obtain ⟨hl,hr⟩ := mem_product.mp (Fintype.mem_piFinset.mp hd i)
  rw [sq,Nat.cast_mul]
  exact mul_le_mul ((Nat.cast_le.mpr (mem_Icc.mp hl).2).trans (Nat.floor_le hR))
    ((Nat.cast_le.mpr (mem_Icc.mp hr).2).trans (Nat.floor_le hR)) (Nat.cast_nonneg _) hR

theorem card_le (hR : 0 ≤ R) (α : Type) [Fintype α] :
    ((tuples α R).card:ℝ) ≤ R^(2*Fintype.card α) := by
  classical
  rw [tuples,Fintype.card_piFinset]
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel,prod_const,card_univ,Nat.cast_pow,
    Nat.cast_mul]
  rw [pow_mul,sq]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul (Nat.floor_le hR) (Nat.floor_le hR) (by positivity) hR) _

theorem summand_le [NeZero N] (hR : 0 ≤ R) (hC : ∀ x, |χ x| ≤ C)
    (W b : ℕ) (h : α → ℤ) (hd : D ∈ tuples α R) :
    |multiplier χ R D * (frequency N W b h D - density W b h D)| ≤
      C^(2*Fintype.card α) * (R^(2*Fintype.card α) / N) := by
  have hc := (abs_nonneg _).trans (hC 0)
  by_cases hm : multiplier χ R D = 0
  · rw [hm,zero_mul,abs_zero]; positivity
  rw [abs_mul]
  exact mul_le_mul (multiplier_le hC _) ((density_error (squarefree_of_multiplier hm)
    W b h).trans (div_le_div_of_nonneg_right (modulus_le hR hd) (Nat.cast_nonneg _)))
    (abs_nonneg _) (by positivity)

theorem interval_error_bound [NeZero N] (hχ : Cutoff χ) (hC : ∀ x, |χ x| ≤ C)
    (hR : 1 < R) (hw : 1 < W) (hb : Nat.Coprime W b) (h : α → ℤ) :
    |interval N χ W b R h - main χ W b R h| ≤
      R^(5*Fintype.card α) * C^(2*Fintype.card α) / N := by
  have hc := (abs_nonneg _).trans (hC 0)
  have hr := zero_lt_one.trans hR
  rw [expand_interval hχ hR hw hb, main,← mul_sub,abs_mul,abs_pow,← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (scale_le (by omega) hR) _)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hd => summand_le hr.le hC W b h hd))
    (abs_nonneg _) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (card_le hr.le α)
    (by positivity)) (by positivity)).trans
  rw [pow_mul,pow_mul]
  ring_nf

  exact le_rfl

theorem pointwise_le (hχ : Cutoff χ) (hC : ∀ x, |χ x| ≤ C) (hR : 1 < R)
    (hw : 0 < W) (n : α → ℕ) :
    |∏ i, localWeight χ W R (n i)| ≤ R^(3*Fintype.card α) * C^(2*Fintype.card α) := by
  have hr := zero_lt_one.trans hR
  rw [abs_prod,pow_mul,pow_mul,← mul_pow,← card_univ,← prod_const]
  refine prod_le_prod (fun _ _ => abs_nonneg _) ?_
  intro i _
  rw [localWeight,abs_mul,abs_pow]
  refine (mul_le_mul (scale_le hw hR) (pow_le_pow_left₀ (abs_nonneg _)
    (truncation hχ hC hR (n i)) _) (by positivity) hr.le).trans_eq ?_
  ring

theorem unwrap [NeZero N] (x : ZMod N) (a : ℤ) (ha : |a| ≤ (B:ℤ))
    (hlo : B ≤ x.val) (hhi : x.val+B < N) :
    ((x+(a:ZMod N)).val:ℤ) = x.val+a := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  have e := ZMod.val_intCast (n:=N) ((x.val:ℤ)+a)
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.cast_add,Int.cast_natCast,
    ZMod.natCast_zmod_val] at e
  exact e

theorem endpoint [NeZero N] (hχ : Cutoff χ) (hC : ∀ x, |χ x| ≤ C) (hR : 1 < R)
    (hw : 0 < W) (b : ℕ) {h : α → ℤ} (hh : ∀ i, |h i| ≤ (B:ℤ)) :
    |cyclic N χ W b R h - interval N χ W b R h| ≤
      4*B*(R^(3*Fintype.card α) * C^(2*Fintype.card α)) / N := by
  have hc := (abs_nonneg _).trans (hC 0)
  have hr := zero_lt_one.trans hR
  refine Twins.TwinForms.interval_error (N := N)
    (fun x => ∏ i, localWeight χ W R (W * (x + (h i : ZMod N)).val + b))
    (fun x => ∏ i, localWeight χ W R (argument W b (h i) x.val).natAbs) B (by positivity)
    (fun x => pointwise_le hχ hC hR hw (fun i => W*(x+(h i : ZMod N)).val+b))
    (fun x => pointwise_le hχ hC hR hw (fun i => (argument W b (h i) x.val).natAbs)) ?_
  intro x hlo hhi
  apply prod_congr rfl
  intro i _
  rw [argument,← unwrap x _ (hh i) hlo hhi,← Int.natCast_mul,
    ← Int.natCast_add,Int.natAbs_natCast]

theorem cyclic_error [NeZero N] (hχ : Cutoff χ) (hC : ∀ x, |χ x| ≤ C) (hc : 1 ≤ C)
    (hR : 1 < R) (hw : 1 < W) (hb : Nat.Coprime W b) {h : α → ℤ}
    (hh : ∀ i, |h i| ≤ (N.sqrt:ℤ)) (hk : Fintype.card α ≤ k)
    (hs : R^(10*k+2) ≤ N) :
    |cyclic N χ W b R h - main χ W b R h| ≤ 5*C^(2*k)/R := by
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
  refine (abs_sub_le _ (interval N χ W b R h) _).trans
    ((add_le_add (endpoint hχ hC hR (by omega) b hh)
      (interval_error_bound hχ hC hR hw hb h)).trans ?_)
  rw [← add_div,div_le_div_iff₀ hn hr]
  calc
    _ = (4 * (N.sqrt * (R^(3*Fintype.card α) * R)) + R^(5*Fintype.card α)*R) *
        C^(2*Fintype.card α) := by ring
    _ ≤ (4 * N + (N:ℝ)) * C^(2*k) := by gcongr
    _ = _ := by ring

end Progressions.Selberg
