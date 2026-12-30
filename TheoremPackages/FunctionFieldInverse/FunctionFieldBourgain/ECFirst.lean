import FunctionFieldBourgain.ECCRT

/-! # Kuo–Liu–Zhao Lemma 2.2, number of singular head tuples -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset
open scoped Classical
variable {F T J I : Type*} [Field F] [Fintype F] [Fintype T] [Fintype J] [Fintype I]
    {P k : ℕ} {W : Finset F[X]} {d : I → ℕ}

def SingularAt {w : F[X]} (hw : Irreducible w) (d : I → ℕ) (x : J → F[X]) : Prop :=
  letI : Fact (Irreducible w) := ⟨hw⟩
  (derivativeMatrix d (AdjoinRoot.mk w ∘ x)).rank < Fintype.card I

theorem local_singular_bound {w : F[X]} (hw : Irreducible w)
    (hk : 0 < k) (hk' : ∀ i, d i ≤ k) (hd : ∀ i, 0 < d i)
    (hi : Function.Injective d) (hp : ∀ i, (d i:F) ≠ 0)
    (x : T → J → F[X]) (hr : ∀ t, SingularAt hw d (x t)) :
    (residueTuples w x).card ≤
      2*k^Fintype.card J * (Fintype.card F)^(w.natDegree*(Fintype.card I-1)) := by
  let : Fact (Irreducible w) := ⟨hw⟩
  let b := (AdjoinRoot.powerBasis hw.ne_zero).basis
  let : Fintype (AdjoinRoot w) := Module.fintypeOfFintype b
  have hq : Fintype.card (AdjoinRoot w) = (Fintype.card F)^w.natDegree := by
    rw [Module.card_eq_pow_finrank (K:=F),Module.finrank_eq_card_basis b,Fintype.card_fin,
      AdjoinRoot.powerBasis_dim]
  have hz (i) : (d i:AdjoinRoot w) ≠ 0 := by
    rw [← map_natCast (AdjoinRoot.of w)]
    exact (map_ne_zero_iff _ (AdjoinRoot.of w).injective).mpr (hp i)
  rw [← Fintype.card_coe,pow_mul,← hq]
  apply lemma_2_1 hk hk' hd hi hz (fun u : ↥(residueTuples w x) => u.val) Subtype.val_injective
  intro u
  obtain ⟨t,_,he⟩ := mem_image.mp u.2
  rw [← he]
  exact hr t

theorem singular_crt (hm : ∀ w ∈ W, Monic w) (hw : ∀ w ∈ W, Irreducible w)
    (hP : (totalModulus W).natDegree ≤ P)
    (hk : 0 < k) (hk' : ∀ i, d i ≤ k) (hd : ∀ i, 0 < d i)
    (hi : Function.Injective d) (hp : ∀ i, (d i:F) ≠ 0)
    (x : T → J → F[X]) (hx : Function.Injective x) (hB : ∀ t j, x t j ∈ ball F P)
    (hr : ∀ w, ∀ h : w ∈ W, ∀ t, SingularAt (hw w h) d (x t)) :
    Fintype.card T ≤ (2*k^Fintype.card J)^W.card * (Fintype.card F)^
      ((P-(totalModulus W).natDegree)*Fintype.card J +
        (totalModulus W).natDegree*(Fintype.card I-1)) := by
  have h := prod_le_prod' (s:=W) fun w h =>
    local_singular_bound (hw w h) hk hk' hd hi hp x (hr w h)
  refine (crt_count hm hw hP x hx hB).trans ((Nat.mul_le_mul_left _ h).trans_eq ?_)
  rw [prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,← sum_mul,
    ← natDegree_prod W (fun w => w) (fun w h => (hw w h).ne_zero),pow_add,mul_left_comm]
  rfl

end FunctionFieldBourgain.EC
