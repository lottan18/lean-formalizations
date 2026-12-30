import LottTheorems.Simplex.Arithmetic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Chinese remainder factorization of the image of a cut matrix

The matrix identity in Lemma 8.5 holds before summing over primitive
numerators, coordinatewise under the standard CRT ring equivalence. -/

namespace LottTheorems.Simplex
open Matrix
noncomputable section

/-- Reduction of the entries and the input vector commutes with matrix action. -/
theorem map_mulVec_entries {ι κ R A : Type*} [Fintype κ] [Semiring R] [Semiring A]
    (f : R →+* A) (M : Matrix ι κ R) (x : κ → R) :
    (M.map f).mulVec (f ∘ x) = f ∘ M.mulVec x := by
  funext j
  simp [Matrix.mulVec, dotProduct, map_sum]

/-- Over a product ring, the image is the product of the images over its factors. -/
theorem matrixImageCard_ringEquivPi {ι κ P R : Type*} [Fintype κ] [Fintype P]
    [Semiring R] {A : P → Type*} [∀ p, Semiring (A p)]
    (e : R ≃+* ∀ p, A p) (M : Matrix ι κ R) :
    matrixImageCard M = ∏ p, matrixImageCard (M.map ((Pi.evalRingHom A p).comp e.toRingHom)) := by
  classical
  let f (p : P) : R →+* A p := (Pi.evalRingHom A p).comp e.toRingHom
  let S (p : P) := Set.range (M.map (f p)).mulVec
  let F (y : Set.range M.mulVec) : ∀ p, S p := fun p => ⟨f p ∘ y.val, by
    obtain ⟨x,hx⟩ := y.property
    exact ⟨_,(map_mulVec_entries (f p) M x).trans (congrArg (fun v => f p ∘ v) hx)⟩⟩
  have hinj : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    funext j
    apply e.injective
    funext p
    exact congrFun (congrArg Subtype.val (congrFun h p)) j
  have hsurj : Function.Surjective F := by
    intro y
    choose x hx using fun p => (y p).property
    let v (j : κ) := e.symm (fun p => x p j)
    refine ⟨⟨M.mulVec v,Set.mem_range_self v⟩, ?_⟩
    funext p
    apply Subtype.ext
    change f p ∘ M.mulVec v = _
    rw [← map_mulVec_entries]
    have hv : f p ∘ v = x p := by funext j; exact congrFun (e.apply_symm_apply _) p
    rw [hv]
    exact hx p
  calc
    _ = Nat.card (∀ p, S p) := Nat.card_congr (Equiv.ofBijective F ⟨hinj,hsurj⟩)
    _ = _ := Nat.card_pi

/-- The prime-power product formula used in (8.12), including the empty
product when q = 1. Applying it to 2 • M gives the doubled cut matrix. -/
theorem matrixImageCard_primePower_product {ι κ : Type*} [Fintype κ] {q : ℕ}
    (hq : q ≠ 0) (M : Matrix ι κ (ZMod q)) :
    matrixImageCard M = ∏ p : q.primeFactors,
      matrixImageCard (M.map (ZMod.castHom (Nat.ordProj_dvd q (p:ℕ))
        (ZMod ((p:ℕ) ^ q.factorization p)))) := by
  apply (matrixImageCard_ringEquivPi (ZMod.equivPi q hq) M).trans
  apply Finset.prod_congr rfl
  intro p _
  have he : (Pi.evalRingHom (fun j : q.primeFactors => ZMod (j.val ^ q.factorization j.val)) p).comp
      (ZMod.equivPi q hq).toRingHom = ZMod.castHom (Nat.ordProj_dvd q (p:ℕ))
        (ZMod ((p:ℕ)^q.factorization p)) := Subsingleton.elim _ _
  rw [he]


open scoped ENNReal in
theorem matrixImageCard_rpow_primePower_product {ι κ : Type*} [Fintype κ] {q : ℕ}
    (hq : q ≠ 0) (M : Matrix ι κ (ZMod q)) (r : ℝ) :
    (matrixImageCard M : ℝ≥0∞)^r = ∏ p : q.primeFactors,
      (matrixImageCard (M.map (ZMod.castHom (Nat.ordProj_dvd q (p:ℕ))
        (ZMod ((p:ℕ)^q.factorization p)))) : ℝ≥0∞)^r := by
  rw [matrixImageCard_primePower_product hq, Nat.cast_prod]
  exact (ENNReal.prod_rpow_of_ne_top (fun p _ => ENNReal.natCast_ne_top _) r).symm

/-- A numerator vector is primitive if each prime divisor of the modulus
fails to divide at least one coordinate. -/
def primitiveNumerator {ι : Type*} {q : ℕ} (a : ι → ZMod q) : Prop :=
  ∀ p : q.primeFactors, ∃ i, ¬ (p:ℕ) ∣ (a i).val

abbrev primePowerComponent {q : ℕ} (p : q.primeFactors) :=
  ZMod (p.val ^ q.factorization p.val)

instance primePowerComponent_neZero {q : ℕ} (p : q.primeFactors) :
    NeZero (p.val ^ q.factorization p.val) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩

/-- The standard CRT, applied simultaneously at every edge coordinate. -/
def numeratorCRT (ι : Type*) (q : ℕ) (hq : q ≠ 0) :
    (ι → ZMod q) ≃ ∀ p : q.primeFactors, ι → primePowerComponent p where
  toFun a p i := ZMod.equivPi q hq (a i) p
  invFun b i := (ZMod.equivPi q hq).symm (fun p => b p i)
  left_inv a := funext fun i => (ZMod.equivPi q hq).symm_apply_apply (a i)
  right_inv b := funext fun p => funext fun i =>
    congrFun ((ZMod.equivPi q hq).apply_symm_apply (fun p => b p i)) p

theorem primitiveNumerator_iff_unit {ι : Type*} {q : ℕ} (hq : q ≠ 0) (a : ι → ZMod q) :
    primitiveNumerator a ↔ ∀ p : q.primeFactors, ∃ i, IsUnit (numeratorCRT ι q hq a p i) := by
  let : NeZero q := ⟨hq⟩
  have h (p : q.primeFactors) (i : ι) :
      IsUnit (numeratorCRT ι q hq a p i) ↔ ¬ p.val ∣ (a i).val := by
    have hp := Nat.prime_of_mem_primeFactors p.property
    have hr := hp.factorization_pos_of_dvd hq (Nat.dvd_of_mem_primeFactors p.property)
    have he : ((a i).val : primePowerComponent p) = numeratorCRT ι q hq a p i := by
      have hh := congrFun (map_natCast (ZMod.equivPi q hq) (a i).val) p
      simpa [numeratorCRT] using hh.symm
    rw [← he, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hr, Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
  unfold primitiveNumerator
  simp_rw [h]

open scoped Classical in
/-- A sum over globally primitive numerators factors into the product of sums
over vectors with a unit coordinate in the local ring. -/
theorem sum_primitiveNumerator_crt {ι B : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring B] {q : ℕ}
    [NeZero q] (w : (p : q.primeFactors) → (ι → primePowerComponent p) → B) :
    (∑ a : ι → ZMod q, if primitiveNumerator a then
      ∏ p, w p (numeratorCRT ι q (NeZero.ne q) a p) else 0) =
      ∏ p, ∑ v : ι → primePowerComponent p, if ∃ i, IsUnit (v i) then w p v else 0 := by
  classical
  let e := numeratorCRT ι q (NeZero.ne q)
  let f (p : q.primeFactors) (v : ι → primePowerComponent p) : B :=
    if ∃ i, IsUnit (v i) then w p v else 0
  have hv (a : ι → ZMod q) :
      (if primitiveNumerator a then ∏ p, w p (e a p) else 0) = ∏ p, f p (e a p) := by
    by_cases h : primitiveNumerator a
    · rw [if_pos h]
      have h' := (primitiveNumerator_iff_unit (NeZero.ne q) a).mp h
      exact Finset.prod_congr rfl fun p _ => (if_pos (h' p)).symm
    · rw [if_neg h]
      have h' : ¬ ∀ p, ∃ i, IsUnit (e a p i) := fun hp =>
        h ((primitiveNumerator_iff_unit (NeZero.ne q) a).mpr hp)
      simp only [not_forall] at h'
      obtain ⟨p,hp⟩ := h'
      exact (Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp : f p (e a p) = 0)).symm
  calc
    _ = ∑ a, ∏ p, f p (e a p) := Finset.sum_congr rfl fun a _ => hv a
    _ = ∑ v : (∀ p, ι → primePowerComponent p), ∏ p, f p (v p) :=
      Equiv.sum_comp e (fun v => ∏ p, f p (v p))
    _ = _ := (Fintype.prod_sum f).symm

end
end LottTheorems.Simplex
