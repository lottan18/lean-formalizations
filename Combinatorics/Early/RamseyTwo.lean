import Early.RamseyMainBound
import Early.RamseyTelescoping
import Early.RamseySymmetry

/-! Binomial boundary values and uniqueness, Propositions 2.3 and 3.2.
Our recurrence continues one step further in the number of colors than
Definition 3.1. At two colors it is just Pascal's identity. -/
noncomputable section
open Finset
namespace Early.Ramsey
variable {r : ℕ}

lemma choose_as_quotient {n m : ℕ} (h : m ≤ n) :
    (n.choose m:ℝ) = fact n / (fact m * fact (n-m)) := by
  rw [eq_div_iff (mul_pos (fact_pos _) (fact_pos _)).ne',← mul_assoc]
  unfold fact
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

lemma main_two (x : State 2) :
    mainTerm x = ((x 0+x 1+2).choose (x 0+1) : ℝ) := by
  have he : size x = x 0 + x 1 := Fin.sum_univ_two _
  have hf : ratio x = b (x 0) (x 1) := by
    simp only [ratio,Fin.sum_univ_two,share,b,he,Nat.cast_add]
    ring_nf
  rw [main_closed,hf,b_eq,C,he,denom,Fin.prod_univ_two,
    choose_as_quotient (by omega),
    show x 0 + x 1 + 2 - (x 0 + 1) = x 1 + 1 by omega,
    fact_succ,fact_succ,fact_succ,fact_succ]
  push_cast
  have h₀ := fact_pos (x 0)
  have h₁ := fact_pos (x 1)
  field_simp
  ring

lemma waste_pair (x : State 2) : waste x = 0 :=
  waste_two x ((card_le_univ _).trans (by simp))

theorem proposition_2_3 (x : State 2) : R x ≤ (x 0+x 1+2).choose (x 0+1) := by
  have h := proposition_3_2 x
  rw [main_two,waste_pair,sub_zero] at h
  exact_mod_cast h

/-- Uniqueness in active coordinates. Invariance under permutations
and insensitivity to inactive coordinates are compare_accounts. -/
theorem accounts_unique (M W : State r → ℝ)
    (h₀ : ∀ x, (active x).card ≤ 1 → M x = (size x:ℝ)+2 ∧ W x = 0)
    (h₁ : ∀ x, 2 ≤ (active x).card →
      M x = ∑ i ∈ active x, M (down x i) ∧
      W x = (∑ i ∈ active x, W (down x i)) + (active x).card - 2)
    (x : State r) : M x = mainTerm x ∧ W x = waste x := by
  induction x using state_induction with
  | step x ih =>
    rcases le_or_gt (active x).card 1 with h|h
    · rw [main_small h,waste_small h]
      exact h₀ x h
    rw [main_step h,waste_step h,(h₁ x h).1,(h₁ x h).2,
      sum_congr rfl (fun i hi => (ih i hi).1),sum_congr rfl (fun i hi => (ih i hi).2)]
    exact ⟨rfl,rfl⟩

end Early.Ramsey
