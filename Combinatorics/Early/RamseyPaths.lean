import Early.RamseyAccount
/-! Multinomial coefficients and the paths used in Theorems 3.4 and 3.7.
The casts to ℝ keep the normalizations and the formulas involving quotients
literal. Proposition 2.5 follows from the single-coordinate ratio. -/

noncomputable section
open Finset
namespace Early.Ramsey
variable {r : ℕ} {x b : State r} {i : Fin r} {n : ℕ}

def fact (n : ℕ) : ℝ := (n.factorial:ℝ)
def denom (x : State r) := ∏ i, fact (x i)
def C (x : State r) := fact (size x) / denom x

@[simp] lemma fact_zero : fact 0 = 1 := by simp [fact]
@[simp] lemma fact_one : fact 1 = 1 := by simp [fact]
lemma fact_succ (n : ℕ) : fact (n+1) = (n+1:ℝ)*fact n := by
  simp [fact,Nat.factorial_succ]
lemma fact_pred (hn : 0 < n) : fact n = n * fact (n-1) := by
  have h := fact_succ (n-1)
  rw [Nat.sub_add_cancel hn,Nat.cast_sub hn,Nat.cast_one,sub_add_cancel] at h
  exact h
lemma fact_pos (n : ℕ) : 0 < fact n := by unfold fact; exact_mod_cast Nat.factorial_pos n
lemma denom_pos (x : State r) : 0 < denom x := prod_pos fun _ _ => fact_pos _
lemma C_pos (x : State r) : 0 < C x := div_pos (fact_pos _) (denom_pos _)

lemma C_eq_multinomial (x : State r) : C x = Nat.multinomial univ x := by
  rw [C,div_eq_iff (denom_pos x).ne',mul_comm]
  unfold denom fact size
  exact_mod_cast (Nat.multinomial_spec univ x).symm

def diagonalCoeff (r d : ℕ) := fact (r*d) / (fact d)^r
lemma diagonalCoeff_pos (r d : ℕ) : 0 < diagonalCoeff r d :=
  div_pos (fact_pos _) (pow_pos (fact_pos _) _)

@[simp] lemma C_diag (r d : ℕ) : C (diag r d) = diagonalCoeff r d := by
  simp [C,diagonalCoeff,denom]

@[simp] lemma C_zero (r : ℕ) : C (0 : State r) = 1 := by simp [C,size,denom]

@[simp] lemma C_mark (S : Finset (Fin r)) : C (mark S) = fact S.card := by
  have he : denom (mark S) = 1 := prod_eq_one fun i _ => by
    by_cases hi : i ∈ S <;> simp [hi]
  simp [C,he]

lemma denom_active (x : State r) : denom x = ∏ i ∈ active x, fact (x i) := by
  refine (prod_subset (subset_univ _) fun i _ hi => ?_).symm
  simp [show x i = 0 by simpa using hi]

lemma C_single (h : active x = {i}) : C x = 1 := by
  rw [C,size_single h,denom_active,h,prod_singleton,div_self (fact_pos _).ne']

lemma denom_down (hi : i ∈ active x) : denom x = (x i:ℝ)*denom (down x i) := by
  unfold denom
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => fact (down x i j))
    (mem_univ i),down_self,fact_pred (mem_active.mp hi),mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => by rw [down_ne (mem_erase.mp hj).1]

lemma C_down (hi : i ∈ active x) :
    C (down x i) = (x i:ℝ) / (size x:ℝ) * C x := by
  have h := size_down hi
  have hi0 : 0 < (x i:ℝ) := by exact_mod_cast mem_active.mp hi
  have hn : 0 < (size x:ℝ) := by exact_mod_cast (show 0 < size x by omega)
  rw [C,C,denom_down hi,fact_pred (by omega : 0 < size x),
    show size x - 1 = size (down x i) by omega]
  field_simp

theorem proposition_2_5 (h : (active x).Nonempty) :
    ∑ i ∈ active x, C (down x i) = C x := by
  obtain ⟨i,hi⟩ := h
  have hN : (size x:ℝ) ≠ 0 := by
    have := size_down hi
    exact_mod_cast (show size x ≠ 0 by omega)
  rw [sum_congr rfl (fun j hj => C_down (x:=x) (i:=j) hj),← sum_mul,← sum_div,
    ← Nat.cast_sum,sum_active,div_self hN,one_mul]

open scoped Classical

def ways (x b : State r) := if b ≤ x then C (x-b) else 0

lemma ways_nonneg (x b : State r) : 0 ≤ ways x b := by
  unfold ways
  split
  · exact (C_pos _).le
  exact le_rfl

lemma ways_step (x b : State r) :
    ways x b = (∑ i ∈ active x, ways (down x i) b) + (if b = x then 1 else 0) := by
  by_cases hb : b ≤ x
  · by_cases he : b = x
    · subst b
      have hz (i : Fin r) (hi : i ∈ active x) : ¬ x ≤ down x i := by
        intro h
        have hh : x i ≤ down x i i := h i
        rw [down_self] at hh
        have := mem_active.mp hi
        omega
      have hu (i) (hi : i ∈ active x) : ways (down x i) x = 0 := by rw [ways,if_neg (hz i hi)]
      rw [sum_eq_zero hu]
      have he : x - x = 0 := by ext; simp
      simp [ways,he]
    have hne : (active (x-b)).Nonempty := by
      by_contra hn
      have hz := eq_zero_of_active_empty (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
      apply he
      funext j
      have h₁ : b j ≤ x j := hb j
      have h₂ : x j - b j = 0 := congrFun hz j
      omega
    have hsub : active (x-b) ⊆ active x := active_mono (fun _ => Nat.sub_le _ _)
    have hz (i : Fin r) (hi : i ∈ active x) (hin : i ∉ active (x-b)) :
        ways (down x i) b = 0 := by
      have h₁ := mem_active.mp hi
      have h₂ : ¬ 0 < x i - b i := fun h => hin (mem_active.mpr h)
      unfold ways
      apply if_neg
      intro h
      have h₃ : b i ≤ down x i i := h i
      rw [down_self] at h₃
      omega
    rw [if_neg he,add_zero,← sum_subset hsub hz]
    have hw (i : Fin r) (hi : i ∈ active (x-b)) :
        ways (down x i) b = C (down (x-b) i) := by
      have h₁ : 0 < x i - b i := mem_active.mp hi
      have h₂ : b ≤ down x i := by
        intro j
        by_cases hj : j = i
        · subst j
          change b i ≤ down x i i
          rw [down_self]
          omega
        rw [down_ne hj]
        exact hb j
      rw [ways,if_pos h₂]
      congr 1
      funext j
      by_cases hj : j = i
      · subst j
        simp only [down_self,Pi.sub_apply]
        omega
      simp [hj]
    rw [sum_congr rfl hw,proposition_2_5 hne,ways,if_pos hb]
  have hh : b ≠ x := fun he => hb he.le
  have hu (i : Fin r) (_ : i ∈ active x) : ways (down x i) b = 0 :=
    by rw [ways,if_neg (fun h : b ≤ down x i => hb (h.trans (down_le x i)))]
  rw [sum_eq_zero hu,if_neg hh,ways,if_neg hb,zero_add]

end Early.Ramsey
