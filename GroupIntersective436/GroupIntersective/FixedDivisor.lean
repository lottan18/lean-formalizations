import GroupIntersective.Coefficient

/-! Lemma 6.3 (Rice, Proposition 2.5). Clear the denominators in
Lagrange interpolation at 0, …, k to extract a common divisor. -/
noncomputable section
open Polynomial Finset
open scoped Nat
namespace GroupIntersective

private def basisTerm (k i : ℕ) : ℤ[X] :=
  (∏ j ∈ range i, (X - C (j:ℤ))) *
    ∏ j ∈ range (k-i), (C ((i:ℤ)+1+j) - X)

private theorem basisTerm_degree {k i : ℕ} (hi : i ≤ k) :
    (basisTerm k i).natDegree ≤ k := by
  unfold basisTerm
  apply natDegree_mul_le.trans
  apply le_trans (b := i + (k-i)) _ (le_of_eq (Nat.add_sub_of_le hi))
  apply Nat.add_le_add
  · apply (natDegree_prod_le _ _).trans
    simp only [natDegree_X_sub_C,sum_const,card_range,smul_eq_mul,mul_one,le_refl]
  · apply (natDegree_prod_le _ _).trans
    apply le_trans (b := ∑ _ ∈ range (k-i), 1)
    · apply sum_le_sum
      intro j _
      apply (natDegree_sub_le _ _).trans
      simp only [natDegree_C,natDegree_X,Nat.max_eq_right (Nat.zero_le 1),le_refl]
    · simp

private theorem basisTerm_self (k i : ℕ) :
    (basisTerm k i).eval (i:ℤ) = (i !:ℤ) * ((k-i)!:ℤ) := by
  rw [basisTerm,eval_mul,eval_prod,eval_prod]
  simp only [eval_sub,eval_C,eval_X,Nat.factorial_eq_prod_range_add_one,
    Nat.cast_prod,Nat.cast_add,Nat.cast_one]
  congr 1
  · rw [← prod_range_reflect (fun j : ℕ => (i:ℤ) - j)]
    apply prod_congr rfl
    intro j hj
    have := mem_range.mp hj
    omega
  · apply prod_congr rfl
    intro j _
    ring

private theorem basisTerm_other {k i j : ℕ} (hj : j ≤ k) (hne : j ≠ i) :
    (basisTerm k i).eval (j:ℤ) = 0 := by
  rw [basisTerm,eval_mul,eval_prod,eval_prod]
  simp only [eval_sub,eval_C,eval_X]
  rcases lt_or_gt_of_ne hne with h | h
  · exact mul_eq_zero_of_left (prod_eq_zero (mem_range.mpr h) (sub_self _)) _
  · apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_range.mpr (show j - (i+1) < k-i by omega))
    omega

theorem eq_zero_of_vanish {f : ℤ[X]} {k : ℕ} (hd : f.natDegree ≤ k)
    (hz : ∀ i : ℕ, i ≤ k → f.eval (i:ℤ) = 0) : f = 0 := by
  by_contra hn
  have hs : (range (k+1)).image (fun i : ℕ => (i:ℤ)) ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (hz i (Nat.le_of_lt_succ (mem_range.mp hi))))
  have hc := (card_le_card hs).trans (f.roots.toFinset_card_le.trans ((card_roots' f).trans hd))
  rw [card_image_of_injective _ Nat.cast_injective,card_range] at hc
  omega

private theorem interpolation {f : ℤ[X]} {k : ℕ} (hd : f.natDegree ≤ k) :
    C (k !:ℤ) * f =
      ∑ i ∈ range (k+1), C ((k.choose i:ℤ) * f.eval (i:ℤ)) * basisTerm k i := by
  apply sub_eq_zero.mp
  apply eq_zero_of_vanish (k:=k)
  · apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_C_mul_le _ _).trans hd) ?_
    exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_C_mul_le _ _).trans (basisTerm_degree (Nat.le_of_lt_succ (mem_range.mp hi)))
  · intro j hj
    rw [eval_sub,eval_finsetSum,sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
    · rw [eval_mul,eval_mul,eval_C,eval_C,basisTerm_self]
      have he : (k.choose j:ℤ) * (j !:ℤ) * ((k-j)!:ℤ) = (k !:ℤ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
      rw [← he]
      ring
    · intro i _ hi
      rw [eval_mul,basisTerm_other hj (Ne.symm hi),mul_zero]

def zeroMod (q : ℕ) (f : ℤ[X]) : Prop := ∀ n : ℤ, (q:ℤ) ∣ f.eval n

theorem coeff_dvd_of_zeroMod {k q : ℕ} {f : ℤ[X]} (hd : f.natDegree ≤ k)
    (hz : zeroMod q f) (i : ℕ) : q ∣ k ! * (f.coeff i).natAbs := by
  have hdiv : C (q:ℤ) ∣ C (k !:ℤ) * f := by
    rw [interpolation hd]
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_left (map_dvd C (dvd_mul_of_dvd_right (hz (j:ℤ)) (k.choose j:ℤ))) _
  have he := Int.natAbs_dvd_natAbs.mpr ((C_dvd_iff_dvd_coeff _ _).mp hdiv i)
  simpa [coeff_C_mul, Int.natAbs_mul] using he

theorem lemma_6_3 {k q : ℕ} {f : ℤ[X]} (hd : f.natDegree ≤ k)
    (hz : zeroMod q f) :
    q ∣ k ! * (range (k+1)).gcd (fun i => (f.coeff i).natAbs) := by
  have ht : q ∣ (range (k+1)).gcd (fun i => k ! * (f.coeff i).natAbs) :=
    Finset.dvd_gcd fun i _ => coeff_dvd_of_zeroMod hd hz i
  simpa only [Finset.gcd_mul_left,normalize_eq] using ht

def linearContent (f : ℤ[X]) (k : ℕ) : ℕ :=
  (Icc 1 k).gcd fun i => (f.coeff i).natAbs

def derivativeContent (f : ℤ[X]) (k : ℕ) : ℕ :=
  (Icc 1 k).gcd fun i => (f.coeff i).natAbs * i

theorem lemma_6_3_derivative {k q : ℕ} {f : ℤ[X]} (hd : f.natDegree ≤ k)
    (hz : zeroMod q (derivative f)) :
    q ∣ (k-1)! * derivativeContent f k := by
  have hder : (derivative f).natDegree ≤ k-1 := by rw [natDegree_derivative]; omega
  have ht : q ∣ (Icc 1 k).gcd (fun i => (k-1)! * ((f.coeff i).natAbs * i)) := by
    apply Finset.dvd_gcd
    rintro (_|i) hi
    · simp at hi
    · have hdv := coeff_dvd_of_zeroMod hder hz i
      rw [coeff_derivative,Int.natAbs_mul,← Nat.cast_add_one,Int.natAbs_natCast] at hdv
      exact hdv
  simpa only [Finset.gcd_mul_left,normalize_eq,derivativeContent] using ht

theorem derivativeContent_dvd (f : ℤ[X]) (k : ℕ) :
    derivativeContent f k ∣ k ! * linearContent f k := by
  have ht : derivativeContent f k ∣ (Icc 1 k).gcd (fun i => k ! * (f.coeff i).natAbs) := by
    apply Finset.dvd_gcd
    intro i hi
    rw [mul_comm]
    exact (gcd_dvd (f := fun j => (f.coeff j).natAbs * j) hi).trans
      (mul_dvd_mul_left _ (Nat.dvd_factorial (mem_Icc.mp hi).1 (mem_Icc.mp hi).2))
  simpa only [Finset.gcd_mul_left,normalize_eq,linearContent] using ht

end GroupIntersective
