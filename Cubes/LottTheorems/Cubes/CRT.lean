import LottTheorems.Cubes.DivisorCubicMean
import LottTheorems.Cubes.RamanujanBasis
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.QuotientRing

/-!
# Chinese remaindering of the completed arithmetic weight

Fan, Lott, Magyar, Matolcsi and Ruzsa, arXiv:2611.05267v2, equation (29).
The local numerators are obtained by restricting the global character to a
single CRT coordinate. Primitivity makes each of those numerators a unit.
-/

namespace LottTheorems.Cubes
open Finset
noncomputable section

private lemma char_sum {G ι : Type*} [AddCommMonoid G] (χ : AddChar G ℂ)
    (s : Finset ι) (f : ι → G) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

private lemma unit_frequency {n : ℕ} [NeZero n] (χ : AddChar (ZMod n) ℂ)
    (hi : Function.Injective χ) :
    ∃ b : ZMod n, IsUnit b ∧ ∀ x, χ x = ZMod.stdAddChar (b*x) := by
  classical
  have bij : Function.Bijective (ZMod.stdAddChar (N := n)).mulShift :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar n), by simp⟩
  obtain ⟨b, hb⟩ := bij.2 χ
  have hχ (x : ZMod n) : χ x = ZMod.stdAddChar (b*x) :=
    (DFunLike.congr_fun hb x).symm
  have hinj : Function.Injective (b * ·) := fun x y h ↦ hi ((hχ x).trans ((congrArg ZMod.stdAddChar h).trans (hχ y).symm))
  exact ⟨b, IsUnit.isUnit_iff_mulLeft_bijective.mpr ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, hχ⟩

/-- The standard additive character splits across CRT; the restriction to
each coordinate has a unit frequency. Taking a=1 gives the identity for
arbitrary numerators by applying it at the desired residue. -/
theorem exists_crt_unit_frequencies {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (m : ι → ℕ) [∀ i, NeZero (m i)]
    (E : ZMod q ≃+* ((i : ι) → ZMod (m i))) (a : ZMod q) (ha : IsUnit a) :
    ∃ b : (i : ι) → ZMod (m i), (∀ i, IsUnit (b i)) ∧
      ∀ x : ZMod q, ZMod.stdAddChar (a*x) = ∏ i, ZMod.stdAddChar (b i * E x i) := by
  classical
  let χ : AddChar ((i : ι) → ZMod (m i)) ℂ :=
    (ZMod.stdAddChar.mulShift a).compAddMonoidHom E.symm.toAddMonoidHom
  have hχ : Function.Injective χ :=
    ZMod.injective_stdAddChar.comp (ha.mul_right_injective.comp E.symm.injective)
  let χi (i : ι) : AddChar (ZMod (m i)) ℂ :=
    { toFun := fun x ↦ χ (Pi.single i x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by intro x y; rw [Pi.single_add, AddChar.map_add_eq_mul] }
  have hχi (i : ι) : Function.Injective (χi i) := hχ.comp (Pi.single_injective i)
  choose b hb hbχ using fun i ↦ unit_frequency (χi i) (hχi i)
  refine ⟨b, hb, ?_⟩
  have decompose (y : (i : ι) → ZMod (m i)) :
      χ y = ∏ i, ZMod.stdAddChar (b i * y i) := by
    calc
      χ y = χ (∑ i, Pi.single i (y i)) := congrArg χ (Finset.univ_sum_single y).symm
      _ = ∏ i, χ (Pi.single i (y i)) := char_sum χ _ _
      _ = _ := Finset.prod_congr rfl fun i _ ↦ hbχ i (y i)
  intro x
  calc
    _ = χ (E x) := by
      change _ = ZMod.stdAddChar (a * E.symm (E x))
      rw [E.symm_apply_apply]
    _ = _ := decompose (E x)

/-- A normalized complete cubic sum factors into normalized local complete
sums whenever its weight factors over CRT coordinates. -/
theorem completeCubicMean_crt {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (m : ι → ℕ) [∀ i, NeZero (m i)]
    (E : ZMod q ≃+* ((i : ι) → ZMod (m i))) (a : ZMod q) (ha : IsUnit a)
    (w : (i : ι) → ZMod (m i) → ℂ) :
    ∃ b : (i : ι) → ZMod (m i), (∀ i, IsUnit (b i)) ∧
      completeCubicMean a (fun x ↦ ∏ i, w i (E x i)) = ∏ i, completeCubicMean (b i) (w i) := by
  classical
  obtain ⟨b, hb, hχ⟩ := exists_crt_unit_frequencies m E a ha
  refine ⟨b, hb, ?_⟩
  have hphase (x : ZMod q) :
      ZMod.stdAddChar (a*x^3) = ∏ i, ZMod.stdAddChar (b i * (E x i)^3) := by
    refine (hχ (x^3)).trans (Finset.prod_congr rfl fun i _ ↦ ?_)
    have hi : E (x^3) i = (E x i)^3 := congrFun (map_pow E.toRingHom x 3) i
    rw [hi]
  have hnum : (∑ x : ZMod q, (∏ i, w i (E x i)) * ZMod.stdAddChar (a*x^3)) =
      ∏ i, ∑ z : ZMod (m i), w i z * ZMod.stdAddChar (b i*z^3) := by
    let H (i : ι) (z : ZMod (m i)) := w i z * ZMod.stdAddChar (b i*z^3)
    calc
      _ = ∑ x : ZMod q, ∏ i, H i (E x i) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hphase]
        exact Finset.prod_mul_distrib.symm
      _ = ∑ y : (i : ι) → ZMod (m i), ∏ i, H i (y i) :=
        Equiv.sum_comp E.toEquiv (fun y ↦ ∏ i, H i (y i))
      _ = _ := (Fintype.prod_sum H).symm
  have hcard : q = ∏ i, m i := by
    simpa [Fintype.card_pi] using Fintype.card_congr E.toEquiv
  simp only [completeCubicMean, Finset.prod_div_distrib, hnum]
  congr 1
  exact_mod_cast hcard

private lemma weight_modEq {p m n n' : ℕ} (h : n ≡ n' [MOD p^m]) {K : ℕ} (hK : K ≤ m) :
    localWeight p n K = localWeight p n' K := by
  induction K with
  | zero => rfl
  | succ k ih =>
    simp only [localWeight, h.dvd_iff (pow_dvd_pow p hK),
      h.dvd_iff (pow_dvd_pow p (by omega : k ≤ m)), ih (by omega)]

/-- The local residue-class expression in (29), in the representatives used
in (9). With a prime base this is definitionally the paper's local cubic mean
after unfolding its phase. -/
def primePowerCubicMean (p m a : ℕ) [NeZero (p^m)] : ℂ :=
  (∑ n ∈ range (p^m), (localWeight p n ((m+2)/3) : ℂ) *
    ZMod.stdAddChar ((a : ZMod (p^m)) * (n : ZMod (p^m))^3)) / (p : ℂ)^m

private lemma completeCubicMean_primePower (p m : ℕ) [NeZero (p^m)] (a : ZMod (p^m)) :
    completeCubicMean a (fun x ↦ (localWeight p x.val ((m+2)/3) : ℂ)) =
      primePowerCubicMean p m a.val := by
  rw [completeCubicMean, sum_zmod_repr, primePowerCubicMean, Nat.cast_pow]
  congr 1
  exact Finset.sum_congr rfl fun n hn ↦ by
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)]

/-- The completed weight in the middle expression of (29), with prime
powers taken to their exact exponents in the modulus. -/
def completedCubicMean {q : ℕ} [NeZero q] (a : ZMod q) : ℂ :=
  completeCubicMean a fun x ↦ ∏ p : q.primeFactors,
    (localWeight p.val x.val ((q.factorization p.val+2)/3) : ℂ)

/-- Equation (29), including the existence of primitive local numerators. -/
theorem completedCubicMean_factorization {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ∃ b : q.primeFactors → ℕ, (∀ p, ¬p.val ∣ b p) ∧
      completedCubicMean a = ∏ p : q.primeFactors,
        @primePowerCubicMean p.val (q.factorization p.val) (b p)
          ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩ := by
  classical
  let m (p : q.primeFactors) := p.val ^ q.factorization p.val
  let (p : q.primeFactors) : NeZero (m p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let E := ZMod.equivPi q (NeZero.ne q)
  let w (p : q.primeFactors) (z : ZMod (m p)) : ℂ :=
    localWeight p.val z.val ((q.factorization p.val+2)/3)
  obtain ⟨b, hb, hprod⟩ := completeCubicMean_crt m E a ha w
  refine ⟨fun p ↦ (b p).val, ?_, ?_⟩
  · intro p
    have hp := Nat.prime_of_mem_primeFactors p.property
    have he := hp.factorization_pos_of_dvd (NeZero.ne q) (Nat.dvd_of_mem_primeFactors p.property)
    have hc : (b p).val.Coprime (m p) := (ZMod.isUnit_iff_coprime _ _).1 (by simpa using hb p)
    exact hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_right_iff he _ _).1 hc).symm
  · have hw (x : ZMod q) (p : q.primeFactors) :
        localWeight p.val x.val ((q.factorization p.val+2)/3) =
          localWeight p.val (E x p).val ((q.factorization p.val+2)/3) := by
      have hres : (x.val : ZMod (m p)) = E x p := by
        have ht := congrFun (map_natCast E x.val) p
        simpa using ht.symm
      refine weight_modEq (m := q.factorization p.val) ?_ (by omega)
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hres)
    calc
      completedCubicMean a = completeCubicMean a (fun x ↦ ∏ p, w p (E x p)) := by
        unfold completedCubicMean
        congr 1
        funext x
        exact Finset.prod_congr rfl fun p _ ↦ congrArg Complex.ofReal (hw x p)
      _ = _ := hprod.trans (Finset.prod_congr rfl fun p _ ↦ completeCubicMean_primePower _ _ (b p))

/-- The positivity argument concluding (29), using only local positivity. -/
theorem completedCubicMean_nonneg_of_local {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (hloc : ∀ (p : q.primeFactors) (b : ℕ), ¬p.val ∣ b →
      ∃ t : ℝ, 0 ≤ t ∧ @primePowerCubicMean p.val (q.factorization p.val) b
          ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩ = t) :
    ∃ t : ℝ, 0 ≤ t ∧ completedCubicMean a = t := by
  obtain ⟨b, hb, hprod⟩ := completedCubicMean_factorization a ha
  choose t ht hfac using fun p ↦ hloc p (b p) (hb p)
  refine ⟨∏ p, t p, Finset.prod_nonneg (fun p _ ↦ ht p), ?_⟩
  rw [hprod, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun p _ ↦ hfac p

/-- Finite expansion of the completed weight, indexed by the exponents
0 ≤ k_p ≤ ⌈v_p(q)/3⌉. This is the exponent-vector form of the first
equality in (29). -/
theorem completedCubicMean_eq_sum_mixed {q : ℕ} [NeZero q] (a : ZMod q) :
    completedCubicMean a =
      ∑ k : (p : q.primeFactors) → Fin ((q.factorization p.val+2)/3+1),
        (∏ p : q.primeFactors, (primePowerCoefficient p.val (k p).val : ℂ)) *
          completeCubicMean a (fun x ↦ ∏ p : q.primeFactors,
            (primePowerRamanujan p.val x.val (k p).val : ℂ)) := by
  classical
  let I := q.primeFactors
  let K (p : I) := (q.factorization p.val+2)/3
  let T := (p : I) → Fin (K p+1)
  let B (k : T) : ℂ := ∏ p : I, (primePowerCoefficient p.val (k p).val : ℂ)
  let C (k : T) (x : ZMod q) : ℂ := ∏ p : I, (primePowerRamanujan p.val x.val (k p).val : ℂ)
  have localExpansion (p : I) (x : ZMod q) :
      (localWeight p.val x.val (K p) : ℂ) = ∑ k : Fin (K p+1),
        (primePowerCoefficient p.val k.val : ℂ) * (primePowerRamanujan p.val x.val k.val : ℂ) := by
    rw [localWeight_eq_ramanujan_sum (Nat.prime_of_mem_primeFactors p.property),
      Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
    exact (Fin.sum_univ_eq_sum_range _ _).symm
  have expand (x : ZMod q) :
      (∏ p : I, (localWeight p.val x.val (K p) : ℂ)) = ∑ k : T, B k * C k x := by
    simp_rw [localExpansion, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.prod_mul_distrib
  change (∑ x : ZMod q, (∏ p : I, (localWeight p.val x.val (K p) : ℂ)) *
      ZMod.stdAddChar (a*x^3)) / q =
    ∑ k : T, B k * ((∑ x : ZMod q, C k x * ZMod.stdAddChar (a*x^3)) / q)
  simp_rw [expand, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]

end
end LottTheorems.Cubes
