import LottTheorems.Simplex.GramEuler
import LottTheorems.Simplex.ArithmeticCRT

/-! The arithmetic factor at a finite common denominator. The normalization
retains one modulus for each independent entry of the Gram matrix. -/
namespace LottTheorems.Simplex
noncomputable section
open Finset
variable {k d m p b t : ℕ}

theorem residueGramCount_crt (Δ : Fin (k+1) → Point d) (hm : m ≠ 0) (n : ℕ) :
    residueGramCount Δ m n =
      ∏ p : m.primeFactors, residueGramCount Δ (p.val ^ m.factorization p.val) n := by
  let e := ZMod.equivPi m hm
  let f (p : m.primeFactors) : ZMod m →+* primePowerComponent p :=
    (Pi.evalRingHom (fun a : m.primeFactors => primePowerComponent a) p).comp e.toRingHom
  let S (q : ℕ) := {X // residueGramEquations Δ q n X}
  let T (p : m.primeFactors) := S (p.val ^ m.factorization p.val)
  have hiff (X : Fin k → Fin d → ZMod m) : residueGramEquations Δ m n X ↔
      ∀ p : m.primeFactors, residueGramEquations Δ (p.val ^ m.factorization p.val) n
        (fun i j => f p (X i j)) := by
    constructor
    · intro h p i j
      simpa only [map_sum,map_mul,map_natCast,map_intCast] using congrArg (f p) (h i j)
    · intro h i j
      apply e.injective
      funext p
      change f p (∑ r, X i r * X j r) = f p ((n:ZMod m) * (referenceGram Δ i j : ZMod m))
      simpa only [map_sum,map_mul,map_natCast,map_intCast] using h p i j
  let F : S m → ∀ p, T p := fun X p =>
    ⟨fun i j => f p (X.val i j), (hiff X.val).mp X.property p⟩
  have hi : Function.Injective F := by
    intro X Y h
    apply Subtype.ext
    funext i j
    apply e.injective
    funext p
    exact congrFun (congrFun (congrArg Subtype.val (congrFun h p)) i) j
  have hs : Function.Surjective F := by
    intro Y
    let X := fun i j => e.symm fun p => (Y p).val i j
    have hx (p : m.primeFactors) : (fun i j => f p (X i j)) = (Y p).val := by
      funext i j
      exact congrFun (e.apply_symm_apply _) p
    have hg : residueGramEquations Δ m n X := by
      apply (hiff X).mpr
      intro p
      rw [hx p]
      exact (Y p).property
    exact ⟨⟨X,hg⟩, funext fun p => Subtype.ext (hx p)⟩
  exact (Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)).trans Nat.card_pi

namespace LocalGram

def finiteMass (Δ : Fin (k+1) → Point d) (m n : ℕ) : ℝ :=
  (residueGramCount Δ m n : ℝ) * (m:ℝ)^((k+1).choose 2) / (m:ℝ)^(d*k)

theorem finiteMass_crt (Δ : Fin (k+1) → Point d) (hm : m ≠ 0) (n : ℕ) :
    finiteMass Δ m n = ∏ p : m.primeFactors, finiteMass Δ (p.val ^ m.factorization p.val) n := by
  have he : (∏ p : m.primeFactors, ((p.val ^ m.factorization p.val:ℕ):ℝ)) = m := by
    rw [← Nat.cast_prod]
    exact congrArg (Nat.cast : ℕ → ℝ)
      ((prod_attach m.primeFactors (fun p => p ^ m.factorization p)).trans
        (Nat.prod_primeFactors_pow_factorization hm).symm)
  unfold finiteMass
  rw [prod_div_distrib,prod_mul_distrib,prod_pow,prod_pow,he,
    residueGramCount_crt Δ hm n,Nat.cast_prod]

theorem finiteMass_pow (Δ : Fin (k+1) → Point d) (p t n : ℕ) [NeZero p] :
    finiteMass Δ (p^t) n = factor k d p t * (residueGramCount Δ (p^t) n : ℝ) := by
  have hp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have he : (k:ℝ)*((k:ℝ)+1-2*d)/2 = (((k+1).choose 2 : ℕ):ℝ) - ↑(d*k) := by
    have hc := Nat.add_one_mul_choose_eq k 1
    simp only [Nat.choose_one_right] at hc
    have ht : (2:ℝ) * ((k+1).choose 2:ℝ) = ((k:ℝ)+1)*k := by
      exact_mod_cast (show 2*((k+1).choose 2) = (k+1)*k by linarith)
    push_cast
    linarith
  unfold finiteMass factor
  rw [mul_assoc (t:ℝ), mul_div_assoc (t:ℝ), he, Real.rpow_natCast_mul hp.le,
    Real.rpow_sub (pow_pos hp t), Real.rpow_natCast,Real.rpow_natCast,Nat.cast_pow]
  ring

theorem finiteMass_ge (Δ : Fin (k+1) → Point d) (n : ℕ) [NeZero p] {μ : ℤ}
    (hμ : (p:ℤ)^b * μ = 2) (hu : IsUnit (μ : ZMod p)) (ht : b+1 ≤ t) :
    mass (target Δ n) d p b (b+1) ≤ finiteMass Δ (p^t) n := by
  have hm : mass (target Δ n) d p b (b+1) ≤ mass (target Δ n) d p b t := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact ih.trans (mass_step _ d hμ hu ht)
  rw [finiteMass_pow]
  apply hm.trans
  refine mul_le_mul_of_nonneg_left ?_ (factor_pos k d p t).le
  exact_mod_cast regular_le_count (p:=p) Δ n b t

theorem finiteMass_odd (Δ : Fin (k+1) → Point d) (n : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : 4*k+8 ≤ d) (ht : 0 < t) :
    1 - 1/(p:ℝ)^2 ≤ finiteMass Δ (p^t) n := by
  have : Fact p.Prime := ⟨hp⟩
  have hu : IsUnit ((2:ℤ) : ZMod p) := by
    have hcop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
      (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    simpa using (ZMod.isUnit_iff_coprime 2 p).mpr hcop.symm
  apply (normalized_regular_ge hp2 hd Δ n).trans
  apply le_trans _ (finiteMass_ge (b:=0) Δ n (by simp) hu ht)
  unfold mass
  rw [show factor k d p (0+1) = (p:ℝ)^((k:ℝ)*((k:ℝ)+1-2*d)/2) by simp [factor]]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  exact_mod_cast regular_first (p:=p) Δ n

def dyadicLower (k d : ℕ) : ℝ := min (factor k d 2 2) (1/(2:ℝ)^(d*k))

theorem dyadicLower_pos (k d : ℕ) : 0 < dyadicLower k d :=
  lt_min (factor_pos k d 2 2) (by positivity)

theorem dyadicLower_le_one (k d : ℕ) : dyadicLower k d ≤ 1 := by
  apply (min_le_right _ _).trans
  exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by positivity)

theorem finiteMass_two_general (Δ : Fin (k+1) → Point d) (n : ℕ)
    (hd : 4*k+8 ≤ d) (ht : 0 < t) :
    dyadicLower k d ≤ finiteMass Δ (2^t) n := by
  by_cases ht' : t = 1
  · rw [ht', pow_one]
    have h1 : 1 ≤ (residueGramCount Δ 2 n : ℝ) := by
      exact_mod_cast binary_first_general Δ n hd
    apply (min_le_right _ _).trans
    unfold finiteMass
    rw [Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by norm_num))) (by positivity)
  apply (min_le_left _ _).trans
  apply le_trans _ (finiteMass_ge (p:=2) (b:=1) (μ:=1) Δ n
    (by norm_num) (by simp) (by omega : 1+1 ≤ t))
  exact le_mul_of_one_le_right (factor_pos _ _ _ _).le
    (by exact_mod_cast binary_seed_general Δ n hd)

theorem finiteMass_two (Δ : Fin (k+1) → Point d) (n : ℕ)
    (hd : 4*k+8 ≤ d) (_hG : ∀ i j, (16:ℤ) ∣ referenceGram Δ i j) (ht : 0 < t) :
    dyadicLower k d ≤ finiteMass Δ (2^t) n :=
  finiteMass_two_general Δ n hd ht

end LocalGram

end
end LottTheorems.Simplex

