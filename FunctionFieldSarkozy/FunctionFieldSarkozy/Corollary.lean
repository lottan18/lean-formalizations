import FunctionFieldSarkozy.Mobius

/-! Chinese remaindering in Corollary 9.1 for the three squarefree supports. -/
namespace FunctionFieldSarkozy.Paper.Tail
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {R : ℕ}

def sites : Rows K R ≃ ((p : primes K R) → Site (Res p)) where
  toFun v p := (v.1 p,v.2.1 p,v.2.2 p)
  invFun t := (fun p => (t p).1,fun p => (t p).2.1,fun p => (t p).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem modulus_eq_iff (v w : LocalTuple K R) :
    modulus v = modulus w ↔ ∀ p, same (v p) (w p) := by
  constructor
  · intro h p
    have he : (v p ≠ 1) ↔ (w p ≠ 1) := by rw [← active_iff,← active_iff,h]
    exact not_iff_not.mp he
  · intro h
    unfold modulus
    refine prod_congr rfl fun p _ => ?_
    simp only [show v p = 1 ↔ w p = 1 from h p]

theorem combined_mul (v w : LocalTuple K R) : combined (v*w) = combined v * combined w := by
  ext f
  simp [combined,AddChar.prod_apply,prod_mul_distrib,AddChar.mul_apply]

theorem admissible_iff (w v : Rows K R) :
    (freq v = freq w ∧ mods v = mods w) ↔ ∀ p, admissible (sites w p) (sites v p) := by
  simp only [freq,← combined_mul,combined_injective.eq_iff,mods,Prod.mk.injEq,modulus_eq_iff,
    funext_iff,Pi.mul_apply,admissible,sites,Equiv.coe_fn_mk,forall_and]

theorem twists_prod (v : Rows K R) :
    twists v = ∏ p, (sites v p).1 1 * (sites v p).2.1 (-1) := by
  simp [twists,combined,AddChar.prod_apply,prod_mul_distrib,sites]

theorem twists_ite (w v : Rows K R) :
    (if freq v = freq w ∧ mods v = mods w then twists v else 0) =
      ∏ p, siteTerm (sites w p) (sites v p) := by
  split
  next h =>
    rw [twists_prod]
    exact prod_congr rfl fun p _ => (if_pos ((admissible_iff w v).mp h p)).symm
  next h =>
    obtain ⟨p,hp⟩ := not_forall.mp (mt (admissible_iff w v).mpr h)
    exact (prod_eq_zero (mem_univ p) (if_neg hp)).symm

theorem twists_sum (w : Rows K R) :
    (∑ v : Rows K R, if freq v = freq w ∧ mods v = mods w then twists v else 0) =
      ∏ p, ∑ t, siteTerm (sites w p) t := by
  simp only [twists_ite,Fintype.prod_sum]
  exact Equiv.sum_comp sites (fun t => ∏ p, siteTerm (sites w p) (t p))

theorem tau_prod (v : LocalTuple K R) : tau (modulus v) = ∏ p, localTau (v p) := by
  simpa only [ram,prod_const,tau,localTau] using ram_eq (fun _ => 2) v

theorem corollary_9_1 (h : ringChar K ≠ 2) (w : Rows K R) :
    ‖∑ v : Rows K R, if freq v = freq w ∧ mods v = mods w then twists v else 0‖ ≤
      tau (mods w).1 ^ 3 * tau (mods w).2.1 ^ 3 := by
  rw [twists_sum,norm_prod,mods]
  simp only [tau_prod,← prod_pow,← prod_mul_distrib]
  first | apply prod_le_prod (fun _ _ => norm_nonneg _) | apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p _
  let : Nontrivial (Res p) := Fintype.one_lt_card_iff_nontrivial.mp
    (by exact_mod_cast res_large p)
  exact local_corollary (res_two_ne_zero h p) (sites w p)

end
end FunctionFieldSarkozy.Paper.Tail
