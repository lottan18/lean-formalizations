import GroupIntersective.GridKernel
import GroupIntersective.ResidueFourier

/-! CRT and inclusion-exclusion. This identifies the kernel with exactly
the numerators in Theorem A, including for composite coordinate moduli. -/
noncomputable section
open Finset
open scoped Classical
namespace GroupIntersective.GS

variable {S T : Finset ℕ}

theorem mod_divides (hc : (↑S : Set ℕ).Pairwise Nat.Coprime) (k : ℤ) :
    (modulus S:ℤ) ∣ k ↔ ∀ q ∈ S, (q:ℤ) ∣ k := by
  unfold modulus
  rw [Nat.cast_prod]
  refine ⟨fun h q hq => (dvd_prod_of_mem (fun i : ℕ => (i:ℤ)) hq).trans h,?_⟩
  apply Finset.prod_dvd_of_coprime
  intro i hi j hj hij
  exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc hi hj hij)

theorem all_mod (hp : ∀ q ∈ S, 0 < q) (hc : (↑S : Set ℕ).Pairwise Nat.Coprime)
    (n k : ℤ) :
    n ≡ k [ZMOD (modulus S:ℤ)] ↔ ∀ q ∈ S, residues n q = residues k q := by
  rw [Int.modEq_iff_dvd,mod_divides hc]
  exact forall_congr' fun q => forall_congr' fun hq => by
    rw [residues_eq n k (hp q hq),Int.modEq_iff_dvd]

theorem pins (S : Finset ℕ) (n : ℤ) (x : Point) :
    ∏ q ∈ S, pin q n x =
      if ∀ q ∈ S, residues n q = x q then (modulus S:ℝ) else 0 := by
  split
  next h =>
    rw [modulus,Nat.cast_prod]
    exact prod_congr rfl fun i hi => by simp [pin,h i hi]
  next h =>
    push Not at h
    obtain ⟨q,hq,hu⟩ := h
    exact prod_eq_zero hq (by simp [pin,hu])

private theorem full_spectrum (hp : ∀ q ∈ S, 0 < q) (hc : (↑S : Set ℕ).Pairwise Nat.Coprime)
    (n k : ℤ) :
    ∑ a ∈ range (modulus S), e (a*((↑(k-n):ℝ)/modulus S)) =
      ((∏ q ∈ S, pin q n (residues k):ℝ):ℂ) := by
  let : NeZero (modulus S) := ⟨(mod_pos hp).ne'⟩
  rw [character_sum,pins]
  simp only [←all_mod hp hc,Int.modEq_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]
  split <;> simp_all

private theorem sub_spectrum (hp : ∀ q ∈ S, 0 < q) (hc : (↑S : Set ℕ).Pairwise Nat.Coprime)
    (ht : T ⊆ S) (n k : ℤ) :
    ∑ a ∈ (range (modulus S)).filter (modulus T ∣ ·), e (a*((↑(k-n):ℝ)/modulus S)) =
      ((∏ q ∈ S \ T, pin q n (residues k):ℝ):ℂ) := by
  have hu : S \ T ⊆ S := sdiff_subset
  have he : modulus S = modulus T * modulus (S \ T) := by
    rw [mul_comm]; exact (prod_sdiff ht).symm
  have hT := mod_pos (S := T) fun q hq => hp q (ht hq)
  rw [←full_spectrum (fun i hi => hp i (hu hi)) (hc.mono hu),he]
  symm
  refine sum_bij (fun a _ => modulus T * a) ?_ ?_ ?_ ?_
  · exact fun a ha => mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left
      (mem_range.mp ha) hT),dvd_mul_right _ _⟩
  · exact fun a _ b _ he => Nat.eq_of_mul_eq_mul_left hT he
  · intro b hb
    obtain ⟨h,⟨a,rfl⟩⟩ := mem_filter.mp hb
    exact ⟨a,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp h)),rfl⟩
  · intro a ha
    congr 1
    push_cast
    have hU := mod_pos (S := S \ T) fun i hi => hp i (hu hi)
    field_simp

private theorem mobius (hc : (↑T : Set ℕ).Pairwise Nat.Coprime) (a : ℕ) :
    (∏ q ∈ T, if q ∣ a then (-1:ℂ) else 0) =
      if modulus T ∣ a then (-1:ℂ)^T.card else 0 := by
  have he : modulus T ∣ a ↔ ∀ q ∈ T, q ∣ a := by
    exact_mod_cast mod_divides hc (a:ℤ)
  simp only [he]
  split
  next h =>
    rw [←prod_const]
    exact prod_congr rfl fun i hi => by simp [h i hi]
  next h =>
    push Not at h
    obtain ⟨q,hq,hu⟩ := h
    exact prod_eq_zero hq (by simp [hu])

theorem spectrum (hp : ∀ q ∈ S, 0 < q) (hc : (↑S : Set ℕ).Pairwise Nat.Coprime)
    (n k : ℤ) :
    ∑ a ∈ numerators S, e (a*((↑(k-n):ℝ)/modulus S)) =
      (kernel S n (residues k):ℂ) := by
  let E (a : ℕ) := e (a*((↑(k-n):ℝ)/modulus S))
  have he (a : ℕ) : (if ∀ q ∈ S, ¬ q ∣ a then E a else 0) =
      (∏ q ∈ S, ((if q ∣ a then (-1:ℂ) else 0)+1)) * E a := by
    split
    next h =>
      rw [prod_eq_one (fun i hi => by simp [h i hi]), one_mul]
    next h =>
      push Not at h
      obtain ⟨q,hq,hu⟩ := h
      rw [prod_eq_zero hq (by simp [hu]),zero_mul]
  change ∑ a ∈ numerators S, E a = _
  rw [numerators,sum_filter]
  simp only [he,prod_add,prod_const_one,mul_one,sum_mul]
  rw [sum_comm]
  have hu : (kernel S n (residues k):ℂ) =
      ∑ T ∈ S.powerset, (-1:ℂ)^T.card * ((∏ q ∈ S \ T, pin q n (residues k):ℝ):ℂ) := by
    simp only [kernel,sub_eq_neg_add,prod_add,prod_const]
    push_cast
    rfl
  rw [hu]
  refine sum_congr rfl fun T ht => ?_
  have hT := mem_powerset.mp ht
  rw [←sub_spectrum hp hc hT,mul_sum,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [mobius (hc.mono hT)]
  simp [ite_mul,E]

end GroupIntersective.GS
