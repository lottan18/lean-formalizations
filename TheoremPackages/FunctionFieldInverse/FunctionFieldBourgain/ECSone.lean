import FunctionFieldBourgain.ECShiftCount

/-! # Kuo–Liu–Zhao Lemma 2.2, case 1 before Hölder -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset LLWProof
open scoped Classical
variable {F T I ι : Type*} [Field F] [Fintype F] [Fintype T] [Fintype I]
    [Fintype ι] {P k : ℕ} {W : Finset F[X]} {d : I → ℕ}

def head (p : ℕ) (r : ι → ℕ) (x : I ⊕ I → F[X]) (j : ↥(shadow p r)) :=
  (∑ i, x (Sum.inl i) ^ j.val) - ∑ i, x (Sum.inr i) ^ j.val

/-- The left side counts completions of pairs of r-tuples that are singular
at every prime in W. The two halves of x are indexed by the disjoint sum. -/
theorem singular_case (hm : ∀ w ∈ W, Monic w) (hw : ∀ w ∈ W, Irreducible w)
    (hP : (totalModulus W).natDegree ≤ P)
    (hk : 0 < k) (hk' : ∀ i, d i ≤ k) (hd : ∀ i, 0 < d i)
    (hi : Function.Injective d) (hp : ∀ i, (d i:F) ≠ 0)
    (x : T → I ⊕ I → F[X]) (hx : Function.Injective x) (hB : ∀ t j, x t j ∈ ball F P)
    (hr : ∀ w, ∀ h : w ∈ W, ∀ t, SingularAt (hw w h) d (x t))
    (p s : ℕ) (r : ι → ℕ) :
    (∑ t, ∑ u ∈ tuples F s P, ∑ v ∈ tuples F s P,
      if head p r (x t) + tail p r v = tail p r u then (1:ℝ) else 0) ≤
      ((2*k^(2*Fintype.card I))^W.card * (Fintype.card F)^
        ((P-(totalModulus W).natDegree)*(2*Fintype.card I) +
          (totalModulus W).natDegree*(Fintype.card I-1)) : ℕ) * J F p r s P := by
  have h := singular_crt hm hw hP hk hk' hd hi hp x hx hB hr
  rw [Fintype.card_sum,← two_mul] at h
  apply (sum_le_sum (s:=univ) fun t _ => tail_bound s P (head p r (x t))).trans
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (J_nonneg _ _ _ _ _)

end FunctionFieldBourgain.EC
