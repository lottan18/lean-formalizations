import OddPowers.VMVTJetsDefs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! Taylor interpolation at two centers modulo p.
The first l+m Taylor coefficients of positive order form a
nonsingular system, since the derivative of a polynomial in
the kernel has l+m roots counted with multiplicity. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace OddPowers.VMVT
namespace Jets

variable {p k l m : ℕ}

abbrev Vector (p k : ℕ) := ↥(Icc 1 k) → ZMod p

def form (r : Vector p k) : Polynomial (ZMod p) :=
  ∑ i : ↥(Icc 1 k), C (r i) * X^i.val

def sample (u v : ZMod p) (l m : ℕ) (r : Vector p k) : Vector p l × Vector p m :=
  (fun i => (taylor u (form r)).coeff i.val, fun i => (taylor v (form r)).coeff i.val)

lemma form_degree (r : Vector p k) : (form r).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (mem_Icc.mp i.2).2)

lemma form_coeff (r : Vector p k) (i : ↥(Icc 1 k)) : (form r).coeff i.val = r i := by
  rw [form,finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one]
  · intro j _ hji
    rw [coeff_C_mul,coeff_X_pow,if_neg (show i.val ≠ j.val from
      fun he => hji (Subtype.ext he.symm)),mul_zero]
  · exact fun h => (h (mem_univ _)).elim

lemma taylor_divisor {K : Type*} [Field K] (P : Polynomial K) (u : K) (l : ℕ)
    (hz : ∀ i ∈ Icc 1 l, (taylor u P).coeff i=0) :
    (X-C u)^l ∣ derivative P := by
  have ht : X^l ∣ taylor u (derivative P) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have he : taylor u (derivative P) = derivative (taylor u P) := by
      rw [taylor_apply,taylor_apply,derivative_comp,derivative_X_add_C,one_mul]
    rw [he,coeff_derivative,hz _ (mem_Icc.mpr (by omega)),zero_mul]
  obtain ⟨Q,hQ⟩ := ht
  refine ⟨taylor (-u) Q,?_⟩
  have he := congrArg (taylor (-u)) hQ
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
    map_neg,←sub_eq_add_neg] at he
  exact he

lemma derivative_zero {K : Type*} [Field K] {u v : K} {P : Polynomial K}
    (hk : k=l+m) (hl : 1≤l) (huv : m=0 ∨ u≠v) (hd : P.natDegree≤k)
    (hu : ∀ i ∈ Icc 1 l, (taylor u P).coeff i=0)
    (hv : ∀ i ∈ Icc 1 m, (taylor v P).coeff i=0) : derivative P=0 := by
  have h₁ := taylor_divisor P u l hu
  have h₂ := taylor_divisor P v m hv
  have ht : (X-C u)^l*(X-C v)^m ∣ derivative P := by
    rcases huv with h|h
    · rwa [h,pow_zero,mul_one]
    · have hc := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
      exact hc.pow.mul_dvd h₁ h₂
  by_contra hn
  have he := natDegree_le_of_dvd ht hn
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero u)) (pow_ne_zero _ (X_sub_C_ne_zero v)),
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,mul_one,mul_one] at he
  have := natDegree_derivative_le P
  omega


variable [Fact p.Prime]

lemma sample_injective (u v : ZMod p) (hkp : k<p) (hk : k=l+m) (hl : 1≤l)
    (huv : m=0 ∨ u≠v) : Function.Injective (sample (k:=k) u v l m) := by
  intro r s he
  have hu : ∀ i ∈ Icc 1 l, (taylor u (form r - form s)).coeff i=0 := by
    intro i hi
    rw [map_sub,coeff_sub,sub_eq_zero]
    exact congrFun (congrArg Prod.fst he) (⟨i,hi⟩ : ↥(Icc 1 l))
  have hv : ∀ i ∈ Icc 1 m, (taylor v (form r - form s)).coeff i=0 := by
    intro i hi
    rw [map_sub,coeff_sub,sub_eq_zero]
    exact congrFun (congrArg Prod.snd he) (⟨i,hi⟩ : ↥(Icc 1 m))
  have hd := (natDegree_sub_le (form r) (form s)).trans (max_le (form_degree r) (form_degree s))
  have ht := derivative_zero hk hl huv hd hu hv
  funext i
  have hi := mem_Icc.mp i.property
  have hp : (i.val:ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd hi.1 ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have hc := congrArg (fun P : Polynomial (ZMod p) => P.coeff (i.val-1)) ht
  rw [coeff_derivative,←Nat.cast_add_one,Nat.sub_add_cancel hi.1,coeff_sub,
    form_coeff,form_coeff,coeff_zero] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hp)

lemma sample_surjective (u v : ZMod p) (hkp : k<p) (hk : k=l+m) (hl : 1≤l)
    (huv : m=0 ∨ u≠v) : Function.Surjective (sample (k:=k) u v l m) := by
  apply Function.Bijective.surjective
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨sample_injective u v hkp hk hl huv,?_⟩
  unfold Vector
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Nat.card_Icc,
    Nat.add_sub_cancel,hk,pow_add]

end Jets

end OddPowers.VMVT
end
