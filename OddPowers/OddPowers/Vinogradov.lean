import OddPowers.VMVT

/-! Vinogradov's mean value theorem with the standard pair-of-tuples count.
The proof in VMVT is uniform in the moment order s. This file includes
the empty system of equations and writes the exponents in the usual form. -/
noncomputable section
open Finset Real
namespace OddPowers.VMVT

theorem tuple_bound (d s X : ℕ) :
    (count d s X : ℝ) ≤ (X:ℝ)^(2*s) := by
  have hs : (tuples s X).card = X^s := by
    rw [tuples,Fintype.card_piFinset_const,Nat.card_Icc,Nat.add_sub_cancel]
  have h : count d s X ≤ X^(2*s) := by
    unfold count
    refine (@card_filter_le _ _ _ (fun _ => Classical.propDecidable _)).trans ?_
    rw [card_product,hs,two_mul,pow_add]
  exact_mod_cast h

theorem all_degrees (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ∀ s : ℕ,
      (count d s X : ℝ) ≤ C * ((X:ℝ)^((s:ℝ)+ε) +
        (X:ℝ)^((2:ℝ)*s-(d:ℝ)*(d+1)/2+ε)) := by
  by_cases hd : d = 0
  · subst d
    refine ⟨1,one_pos,?_⟩
    intro X hX s
    rw [one_mul,Nat.cast_zero,zero_mul,zero_div,sub_zero]
    apply (tuple_bound 0 s X).trans
    apply le_add_of_nonneg_of_le (by positivity)
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by push_cast; linarith)
  obtain ⟨C,hC,h⟩ := vinogradov_mean_value d (by omega) ε hε
  refine ⟨C,hC,?_⟩
  intro X hX s
  have ht : (d:ℝ)*(d+1)/2 = tri d := by
    have h₁ : (2:ℝ) * tri d = d * ((d:ℝ)+1) := by
      exact_mod_cast twice_tri d
    linarith
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  apply (h X hX s).trans_eq
  rw [ht,rpow_add hx,rpow_add hx,rpow_natCast]
  ring

end OddPowers.VMVT
end

