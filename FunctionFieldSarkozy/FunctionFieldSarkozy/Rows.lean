import FunctionFieldSarkozy.Growth
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The ordered prime system and inductive minimum-degree construction in §10. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n m : ℕ}

structure OrderedPrimes [Fintype K] (n : ℕ) where
  P : Fin (J K n) → K[X]
  onto : ∀ p ∈ primes K n, ∃ j, P j = p
  valid : ∀ j, P j ∈ primes K n
  coprime : Pairwise (fun i j => IsCoprime (P i) (P j))
  ordered : Monotone (fun i => (P i).natDegree)
  total : ∑ j, (P j).natDegree = degreeMass K n

def orderedPrimes (K : Type*) [Field K] [Fintype K] (n : ℕ) : OrderedPrimes (K:=K) n := by
  let e₀ : Fin (J K n) ≃ primes K n := (primes K n).equivFin.symm
  let d := fun i => (e₀ i).val.natDegree
  let e := (Tuple.sort d).trans e₀
  have h (i : Fin (J K n)) := (mem_primes.mp (e i).property).2
  refine ⟨fun i => (e i).val,?_,fun j => (e j).property,?_,Tuple.monotone_sort d,?_⟩
  · intro p hp
    exact ⟨e.symm ⟨p,hp⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  · intro i j hij
    apply (h i).1.coprime_iff_not_dvd.mpr
    intro hd
    apply hij
    apply e.injective
    exact Subtype.ext (((h i).1.associated_of_dvd (h j).1 hd).eq_of_normalized
      (h i).2.normalize_eq_self (h j).2.normalize_eq_self)
  · exact (e.sum_comp (fun p => p.val.natDegree)).trans (sum_attach _ _)

/-- CRT with a prescribed leading term above the degree of the modulus. -/
theorem monic_representative {I : Type*} [Fintype I] (P : I → K[X])
    (hi : ∀ i, Irreducible (P i)) (hm : ∀ i, (P i).Monic)
    (hc : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (u : I → K[X]) {t : ℕ} (h₀ : 0 < ∑ i, (P i).natDegree)
    (ht : ∑ i, (P i).natDegree ≤ t) :
    ∃ f : K[X], f.Monic ∧ (∀ i, P i ∣ f - u i) ∧ f.natDegree = t := by
  let D := fun i => Ideal.span {P i}
  have hD : Pairwise (Function.onFun IsCoprime D) :=
    fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc hij)
  obtain ⟨a,ha⟩ := Ideal.pi_quotient_surjective hD (fun i => Ideal.Quotient.mk (D i) (u i))
  let M := ∏ i, P i
  have hM : M.natDegree = ∑ i, (P i).natDegree := natDegree_prod _ _ (fun i _ => (hi i).ne_zero)
  rw [← hM] at h₀ ht
  let B := X^(t-M.natDegree) * M
  have hB : B.Monic := (monic_X_pow _).mul (monic_prod_of_monic _ _ fun i _ => hm i)
  have hdB : B.natDegree = t := by
    unfold B
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero)
        (monic_prod_of_monic _ _ fun i _ => hm i).ne_zero, natDegree_X_pow]
    exact Nat.sub_add_cancel ht
  have hl : (a % M).natDegree < B.natDegree := by
    rw [hdB]
    exact (natDegree_mod_lt a h₀.ne').trans_le ht
  refine ⟨B + a % M,hB.add_of_left (degree_lt_degree hl),?_,
    (natDegree_add_eq_left_of_natDegree_lt hl).trans hdB⟩
  intro i
  have hh : P i ∣ a - u i := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (ha i))
  have hdiv : P i ∣ M := dvd_prod_of_mem _ (mem_univ i)
  rw [add_sub_assoc,EuclideanDomain.mod_eq_sub_mul_div,sub_right_comm]
  exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_sub hh (dvd_mul_of_dvd_left hdiv _))

def Record (R : Fin m → K[X] → Prop) (S : ℕ) (F : Fin m → K[X]) (i : Fin m) : Prop :=
  R i (F i) ∧ (∀ j < i, (F j).natDegree < (F i).natDegree) ∧
    (F i).natDegree ≤ S + i.val ∧
    ∀ f, R i f → (∀ j < i, (F j).natDegree < f.natDegree) → (F i).natDegree ≤ f.natDegree

/-- At each step use a least degree satisfying the congruences and strict growth. -/
theorem least_sequence (R : Fin m → K[X] → Prop) (S : ℕ)
    (h : ∀ i t, S ≤ t → ∃ f, R i f ∧ f.natDegree = t) :
    ∃ F, ∀ i, Record R S F i := by
  suffices ∀ t : ℕ, t ≤ m → ∃ F, ∀ i : Fin m, i.val < t → Record R S F i by
    obtain ⟨F,hF⟩ := this m le_rfl
    exact ⟨F,fun i => hF i i.isLt⟩
  intro t
  induction t with
  | zero => exact fun _ => ⟨0, fun i h => False.elim (Nat.not_lt_zero i h)⟩
  | succ t ih =>
    intro ht
    obtain ⟨F,hF⟩ := ih (by omega)
    let i : Fin m := ⟨t,ht⟩
    let Good := fun d => ∃ f, R i f ∧ (∀ j < i, (F j).natDegree < f.natDegree) ∧ f.natDegree = d
    have hex : Good (S+t) := by
      obtain ⟨f,hf,hd⟩ := h i (S+t) (by omega)
      refine ⟨f,hf,?_,hd⟩
      intro j hj
      rw [hd]
      exact lt_of_le_of_lt (hF j hj).2.2.1 (Nat.add_lt_add_left hj _)
    have hgood : ∃ d, Good d := ⟨_,hex⟩
    obtain ⟨f,hf,hgt,he⟩ := Nat.find_spec hgood
    let G := Function.update F i f
    have hold (j : Fin m) (hj : j < i) : G j = F j := Function.update_of_ne hj.ne _ _
    refine ⟨G,?_⟩
    intro j hj
    rcases (show j ≤ i from Nat.le_of_lt_succ hj).eq_or_lt with rfl | hji
    · unfold Record
      rw [show G i = f from Function.update_self _ _ _]
      refine ⟨hf,fun k hk => by rw [hold k hk]; exact hgt k hk,
        he.trans_le (Nat.find_min' hgood hex),?_⟩
      intro x hx hxg
      refine he.trans_le (Nat.find_min' hgood ⟨x,hx,?_,rfl⟩)
      intro k hk
      rw [← hold k hk]
      exact hxg k hk
    · obtain ⟨hr,hu,hd,hl⟩ := hF j hji
      unfold Record
      rw [hold _ hji]
      refine ⟨hr,fun k hk => by rw [hold k (hk.trans hji)]; exact hu k hk,hd,?_⟩
      intro x hx hxg
      exact hl x hx fun k hk => by rw [← hold k (hk.trans hji)]; exact hxg k hk

end
end FunctionFieldSarkozy.Paper
