import FunctionFieldBourgain.ECAffine
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Singular tuples in the one-variable Jacobian, KLZ Lemma 2.1
A row dependence supplies a nonzero polynomial vanishing at every
coordinate of the tuple. All nonzero multiples are also relations. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset
open scoped Classical
variable {I J E : Type*} [Fintype I] [Field E] {d : I → ℕ} {k : ℕ}

def derivativeMatrix (d : I → ℕ) (x : J → E) :=
  Matrix.of fun i j => (d i : E) * x j ^ (d i - 1)

def relation (d : I → ℕ) (c : I → E) :=
  ∑ i, monomial (d i-1) (c i * (d i:E))

theorem relation_ne (hd : ∀ i, 0 < d i) (hi : Function.Injective d)
    (hp : ∀ i, (d i:E) ≠ 0) {c : I → E} (hc : c ≠ 0) :
    relation d c ≠ 0 := by
  obtain ⟨i,he⟩ := Function.ne_iff.mp hc
  intro h
  have h' := congrArg (fun P : E[X] => P.coeff (d i-1)) h
  dsimp only [relation] at h'
  rw [finsetSum_coeff,sum_eq_single i,coeff_monomial,if_pos rfl,coeff_zero] at h'
  · exact mul_ne_zero he (hp i) h'
  · intro j _ hne
    have hn : d j - 1 ≠ d i - 1 := fun he' => hne (hi (by
      have := hd i
      have := hd j
      omega))
    rw [coeff_monomial,if_neg hn]
  · simp

theorem relation_code (hk : 0 < k) (hk' : ∀ i, d i ≤ k) :
    ∃ label : (I → E) → E → Fin k, ∀ c : I → E, relation d c ≠ 0 →
      ∀ x y : E, (relation d c).eval x = 0 → (relation d c).eval y = 0 →
        label c x = label c y → x = y := by
  let S (c : I → E) := (relation d c).roots.toFinset
  have hs (c : I → E) : (S c).card ≤ k := (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans ((Nat.sub_le _ _).trans (hk' i))))
  have hm (c : I → E) (hc : relation d c ≠ 0) (x) (hx : (relation d c).eval x = 0) :
      x ∈ S c := Multiset.mem_toFinset.mpr ((mem_roots hc).mpr hx)
  refine ⟨fun c x => if h : x ∈ S c then Fin.castLE (hs c)
    ((S c).equivFin ⟨x,h⟩) else ⟨0,hk⟩,?_⟩
  intro c hc x y hx hy he
  dsimp only at he
  rw [dif_pos (hm c hc x hx),dif_pos (hm c hc y hy)] at he
  exact congrArg Subtype.val ((S c).equivFin.injective (Fin.castLE_injective _ he))

theorem row_relation {x : J → E} (h : ¬LinearIndependent E (derivativeMatrix d x).row) :
    ∃ c : I → E, c ≠ 0 ∧ ∀ u : E, ∀ j, (relation d (fun i => u * c i)).eval (x j) = 0 := by
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨c,fun he => hi (congrFun he i),?_⟩
  intro u j
  have he := congrFun hc j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,derivativeMatrix,
    Matrix.row,Matrix.of_apply,Pi.zero_apply] at he
  simp only [relation,eval_finsetSum,eval_monomial,mul_assoc,← mul_sum]
  rw [he,mul_zero]

end FunctionFieldBourgain.EC
