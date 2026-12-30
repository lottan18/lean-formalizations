import Progressions.TerminalFormsRect
import Progressions.Polylog

/-! # Size of shifts in Proposition 2.1

The input polynomials can have arbitrary finite sets of variables.
Counting monomials and bounding each term gives a single square-root
bound valid for all rectangles and all polynomial systems under test.
-/
open Finset MvPolynomial Filter Real
noncomputable section
namespace Progressions.Rect

variable {σ : Type} [Fintype σ] {D V J U : ℕ} {p : MvPolynomial σ ℤ}

theorem Bound.support_card (hp : Bound D V p) (hj : Fintype.card σ ≤ J) :
    p.support.card ≤ (D+1)^J := by
  classical
  let f (m : p.support) (i : σ) : Fin (D+1) :=
    ⟨m.val i, Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i m.property).trans
      ((degreeOf_le_totalDegree p i).trans hp.degree))⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) hj)

theorem Bound.eval_le (hp : Bound D V p) (hj : Fintype.card σ ≤ J)
    (hu : 1 ≤ U) {m : σ → ℕ} (hm : ∀ i, m i ≤ U) (z : ∀ i, Fin (m i)) :
    |eval (sample m z) p| ≤ (((D+1)^J*(V*U^D):ℕ):ℤ) := by
  have hU : (1:ℤ) ≤ U := by exact_mod_cast hu
  have hb (i : σ) : |sample m z i| ≤ (U:ℤ) := by
    rw [sample, abs_of_nonneg (by positivity)]
    exact_mod_cast ((z i).isLt.trans_le (hm i))
  rw [eval_eq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _ ∈ p.support, (V:ℤ)*(U:ℤ)^D)
  · apply sum_le_sum
    intro r hr
    rw [abs_mul,abs_prod]
    apply mul_le_mul (hp.coeff r) _ (prod_nonneg fun _ _ => abs_nonneg _)
      (Nat.cast_nonneg _)
    calc
      _ ≤ ∏ i ∈ r.support, (U:ℤ)^(r i) := by
        exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb i) _
      _ ≤ _ := by
        rw [prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ hU ((le_totalDegree hr).trans hp.degree)
  rw [sum_const,nsmul_eq_mul]
  push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.support_card hj) (by positivity)

theorem eventually_shift_bound {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (J D C L : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {σ : Type} [Fintype σ], Fintype.card σ ≤ J →
    ∀ m : σ → ℕ, (∀ i, m i ≤ stepLimit L (size w X)) →
    ∀ p : MvPolynomial σ ℤ, Bound D (modulus w X ^ C) p →
    ∀ z : ∀ i, Fin (m i), |eval (sample m z) p| ≤ ((size w X).sqrt:ℤ) := by
  let k := 1 + (9*C + L*D)
  have ht := size_large hw hw'
  filter_upwards [Divisor.modulus_ready hw hw',ht.eventually (log_large ((D+1:ℕ)^J)),
    ht.eventually (log_large 1), ht.eventually (log_small (k*2) zero_lt_one zero_lt_one)]
    with X hb hc h1 hk
  intro τ _ hj m hm p hp z
  let N := size w X
  have hl : 0 < log N := zero_lt_one.trans h1
  have hu : 1 ≤ stepLimit L N := Nat.le_floor (by simpa using one_le_pow₀ h1.le (n:=L))
  apply (hp.eval_le hj hu hm z).trans
  apply Int.ofNat_le.mpr
  apply Nat.le_sqrt'.mpr
  have hh : (((D+1)^J * (modulus w X^C * stepLimit L N ^ D) : ℕ) : ℝ) ≤ log N ^ k := by
    simp only [Nat.cast_mul,Nat.cast_pow]
    unfold k
    rw [pow_add (log N) 1, pow_one,pow_add (log N) (9*C),pow_mul,pow_mul]
    refine mul_le_mul (by exact_mod_cast hc.le) (mul_le_mul ?_ ?_ (by positivity)
      (by positivity)) (by positivity) hl.le
    · apply pow_le_pow_left₀ (by positivity)
      exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans hb.1
    · exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ log N ^ L)) _
  have he := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
  rw [← pow_mul] at he
  rw [one_mul,rpow_one] at hk
  exact_mod_cast he.trans hk

end Progressions.Rect
