import Progressions.Earlier.CoherentModels
import Progressions.Earlier.PolynomialExpansion
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.GroupWithZero.Finset

/-!
# The scalar orthogonality interface, with an explicit approximation bridge

Theorem hypotheses in this file are concrete finite inequalities. They are not
axioms. Tao--Ziegler supplies asymptotic bounded-product orthogonality for its
specified dual functions and densification; identifying those functions and
instantiating those analytic estimates is outside these finite lemmas. The new
coherent-model existence proof includes universal polynomial approximation,
fixed-product expansion, normalization, separation and compactness.
-/

open scoped BigOperators
open Finset Set

namespace PrimeLattice.Coherent

universe u v

variable {X C T E : Type*} [Fintype X] [Fintype C] [Fintype T] [Fintype E]

def scalarCorrelation (w ν F : X → ℝ) : ℝ :=
  ∑ x, w x * (ν x - 1) * F x

def productTest (test : T → X → ℝ) (factors : List T) (x : X) : ℝ :=
  (factors.map fun t => test t x).prod

theorem scalarCorrelation_sum (w ν : X → ℝ) (a : E → ℝ) (F : E → X → ℝ) :
    scalarCorrelation w ν (fun x => ∑ e, a e * F e x) =
      ∑ e, a e * scalarCorrelation w ν (F e) := by
  classical
  unfold scalarCorrelation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro x _
  ring

def combinationProduct (test : T → X → ℝ) (β : C × T → ℝ)
    (colors : List C) (raw : List T) (x : X) : ℝ :=
  (colors.map fun c => testCombination test β c x).prod * productTest test raw x

omit [Fintype C] in
/-- Fixed-length product bounds extend to rowwise ℓ¹-bounded linear combinations. -/
theorem combination_product_correlation_bound (w ν : X → ℝ) (test : T → X → ℝ)
    (β : C × T → ℝ) (hrows : ∀ c, (∑ t, |β (c, t)|) ≤ 1)
    (K : ℕ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hproducts : ∀ raw : List T, raw.length ≤ K →
      |scalarCorrelation w ν (productTest test raw)| ≤ τ)
    (colors : List C) (raw : List T) (hlen : colors.length + raw.length ≤ K) :
    |scalarCorrelation w ν (combinationProduct test β colors raw)| ≤ τ := by
  classical
  induction colors generalizing raw with
  | nil =>
    have heq : combinationProduct test β [] raw = productTest test raw := by
      funext x
      simp [combinationProduct]
    rw [heq]
    exact hproducts raw (by simpa using hlen)
  | cons c cs ih =>
    have hexpand : combinationProduct test β (c :: cs) raw =
        fun x => ∑ t, β (c, t) * combinationProduct test β cs (t :: raw) x := by
      funext x
      simp only [combinationProduct, List.map_cons, List.prod_cons, productTest]
      rw [show testCombination test β c x = ∑ t, β (c, t) * test t x from rfl]
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [hexpand, scalarCorrelation_sum]
    calc
      _ ≤ ∑ t, |β (c, t) *
          scalarCorrelation w ν (combinationProduct test β cs (t :: raw))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, |β (c, t)| * τ := by
        apply Finset.sum_le_sum
        intro t _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply ih
        simpa only [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hlen
      _ = τ * ∑ t, |β (c, t)| := by rw [← Finset.sum_mul]; ring
      _ ≤ τ := by nlinarith [hrows c]

def polynomialTest (test : T → X → ℝ) (a : E → ℝ) (factors : E → List T) (x : X) : ℝ :=
  ∑ e, a e * productTest test (factors e) x

omit [Fintype T] in
theorem polynomial_correlation (w ν : X → ℝ) (test : T → X → ℝ)
    (a : E → ℝ) (factors : E → List T) :
    scalarCorrelation w ν (polynomialTest test a factors) =
      ∑ e, a e * scalarCorrelation w ν (productTest test (factors e)) := by
  classical
  unfold scalarCorrelation polynomialTest
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [Fintype T] in
theorem polynomial_correlation_bound (w ν : X → ℝ) (test : T → X → ℝ)
    (a : E → ℝ) (factors : E → List T) (τ : ℝ)
    (hproducts : ∀ e, |scalarCorrelation w ν (productTest test (factors e))| ≤ τ) :
    |scalarCorrelation w ν (polynomialTest test a factors)| ≤ τ * ∑ e, |a e| := by
  rw [polynomial_correlation]
  calc
    _ ≤ ∑ e, |a e * scalarCorrelation w ν (productTest test (factors e))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, |a e| * τ := by
      apply Finset.sum_le_sum
      intro e _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hproducts e) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Uniform approximation costs only the mass of `w * (ν + 1)`. -/
theorem correlation_approximation_bound (w ν F P : X → ℝ) (σ τ : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hν : ∀ x, 0 ≤ ν x)
    (happrox : ∀ x, |F x - P x| ≤ σ)
    (hP : |scalarCorrelation w ν P| ≤ τ) :
    |scalarCorrelation w ν F| ≤ τ + σ * ∑ x, w x * (ν x + 1) := by
  have hsplit : scalarCorrelation w ν F =
      scalarCorrelation w ν P + scalarCorrelation w ν (fun x => F x - P x) := by
    unfold scalarCorrelation
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have herr : |scalarCorrelation w ν (fun x => F x - P x)| ≤
      σ * ∑ x, w x * (ν x + 1) := by
    unfold scalarCorrelation
    calc
      _ ≤ ∑ x, |w x * (ν x - 1) * (F x - P x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, (w x * (ν x + 1)) * σ := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_mul, abs_mul, abs_of_nonneg (hw x)]
        have hνabs : |ν x - 1| ≤ ν x + 1 := by
          apply abs_le.mpr
          constructor <;> linarith [hν x]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hνabs (hw x)) (happrox x)
          (abs_nonneg _) (mul_nonneg (hw x) (by linarith [hν x]))
      _ = _ := by rw [← Finset.sum_mul]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hP herr)

/-- The support-functional upper bound uses only nonnegativity and the total majorant. -/
theorem observed_moment_le_majorant_max (w ν : X → ℝ) (test : T → X → ℝ)
    (p : X × C → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ j, 0 ≤ p j)
    (hmajor : ∀ x, ∑ c, p (x, c) ≤ ν x) (β : C × T → ℝ) :
    (∑ j, momentMap w test p j * β j) ≤
      ∑ x, w x * ν x * maxScore (testCombination test β) x := by
  rw [moment_pairing]
  apply Finset.sum_le_sum
  intro x _
  have hh : (∑ c, p (x, c) * testCombination test β c x) ≤
      ν x * maxScore (testCombination test β) x := by
    calc
      _ ≤ ∑ c, p (x, c) * maxScore (testCombination test β) x :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
          (le_maxScore _ x c) (hp (x, c))
      _ = (∑ c, p (x, c)) * maxScore (testCombination test β) x :=
        (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hmajor x) (maxScore_nonneg _ x)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (hw x)

/-- The new coherent conclusion follows from an explicit scalar maximum-correlation bound. -/
theorem exists_coherent_model_of_max_correlation (w ν : X → ℝ) (test : T → X → ℝ)
    (p : X × C → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hw : ∀ x, 0 ≤ w x) (hp : ∀ j, 0 ≤ p j)
    (hmajor : ∀ x, ∑ c, p (x, c) ≤ ν x)
    (hcorr : ∀ β : C × T → ℝ,
      scalarCorrelation w ν (maxScore (testCombination test β)) ≤ ε * ∑ j, |β j|) :
    ∃ h ∈ (simplex : Set (X × C → ℝ)),
      ∀ j, |momentMap w test p j - momentMap w test h j| ≤ ε := by
  apply exists_model_of_max_control w test (momentMap w test p) ε hε
  intro β
  have hobs := observed_moment_le_majorant_max w ν test p hw hp hmajor β
  have hsplit : (∑ x, w x * ν x * maxScore (testCombination test β) x) =
      (∑ x, w x * maxScore (testCombination test β) x) +
        scalarCorrelation w ν (maxScore (testCombination test β)) := by
    unfold scalarCorrelation
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hsplit] at hobs
  exact hobs.trans (add_le_add le_rfl (hcorr β))

omit [Fintype X] in
/-- Normalized coefficient arrays give bounded scalar test combinations, regardless of color count. -/
theorem testCombination_abs_le_one (test : T → X → ℝ) (β : C × T → ℝ)
    (htest : ∀ t x, |test t x| ≤ 1) (hβ : (∑ j, |β j|) ≤ 1) (c : C) (x : X) :
    |testCombination test β c x| ≤ 1 := by
  classical
  calc
    _ ≤ ∑ t, |β (c, t) * test t x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, |β (c, t)| := by
      apply Finset.sum_le_sum
      intro t _
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (htest t x) (abs_nonneg (β (c, t)))
    _ ≤ ∑ j, |β j| := by
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun a : C => ∑ t : T, |β (a, t)|)
        (fun a _ => Finset.sum_nonneg fun t _ => abs_nonneg _) (Finset.mem_univ c)
    _ ≤ 1 := hβ

/--
Explicit polynomial data bridging bounded-product estimates to the maximum.
Providing this structure requires approximation and correlation proofs; no
existence of such data is postulated here.
-/
structure MaxPolynomialCertificate (w ν : X → ℝ) (test : T → X → ℝ)
    (β : C × T → ℝ) (ε : ℝ) where
  termCount : ℕ
  coeff : Fin termCount → ℝ
  factors : Fin termCount → List T
  approximationError : ℝ
  correlationError : ℝ
  approximationError_nonneg : 0 ≤ approximationError
  correlationError_nonneg : 0 ≤ correlationError
  approximation : ∀ x,
    |maxScore (testCombination test β) x - polynomialTest test coeff factors x| ≤
      approximationError
  productCorrelation : ∀ e,
    |scalarCorrelation w ν (productTest test (factors e))| ≤ correlationError
  budget : correlationError * (∑ e, |coeff e|) +
    approximationError * (∑ x, w x * (ν x + 1)) ≤ ε * ∑ j, |β j|

/--
A complete finite coherent-model implication from explicit polynomial
approximation and bounded-product correlation certificates. The cap is one for
every finite color type. The final theorems below produce the maximum-correlation
control directly from fixed-product bounds; the subsequent scalar norm upgrade
is a separate analytic obligation.
-/
theorem exists_coherent_model_of_polynomial_certificates
    (w ν : X → ℝ) (test : T → X → ℝ) (p : X × C → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (hw : ∀ x, 0 ≤ w x) (hν : ∀ x, 0 ≤ ν x)
    (hp : ∀ j, 0 ≤ p j) (hmajor : ∀ x, ∑ c, p (x, c) ≤ ν x)
    (hcert : ∀ β : C × T → ℝ, Nonempty (MaxPolynomialCertificate w ν test β ε)) :
    ∃ h ∈ (simplex : Set (X × C → ℝ)),
      ∀ j, |momentMap w test p j - momentMap w test h j| ≤ ε := by
  apply exists_coherent_model_of_max_correlation w ν test p ε hε hw hp hmajor
  intro β
  obtain ⟨cert⟩ := hcert β
  have hpoly := polynomial_correlation_bound w ν test cert.coeff cert.factors
    cert.correlationError cert.productCorrelation
  have hcorr := correlation_approximation_bound w ν
    (maxScore (testCombination test β)) (polynomialTest test cert.coeff cert.factors)
    cert.approximationError (cert.correlationError * ∑ e, |cert.coeff e|)
    hw hν cert.approximation hpoly
  exact (le_abs_self _).trans (hcorr.trans cert.budget)

abbrev ColorCube (C : Type*) := C → Set.Icc (-1 : ℝ) 1

def cubeCoordinate (c : C) : ContinuousMap (ColorCube C) ℝ :=
  ⟨fun z => (z c).val, continuous_subtype_val.comp (continuous_apply c)⟩

omit [Fintype X] [Fintype T] [Fintype E] in
/-- A single polynomial approximates maximum on the universal color cube. -/
theorem exists_universal_max_polynomial (η : ℝ) (hη : 0 < η) :
    ∃ P : MvPolynomial C ℝ, ∀ z : ColorCube C,
      |P.eval (fun c => (z c).val) - maxScore (fun c z => (z c).val) z| < η := by
  classical
  let A : Subalgebra ℝ (ContinuousMap (ColorCube C) ℝ) :=
    Algebra.adjoin ℝ (Set.range (cubeCoordinate (C := C)))
  have hsep : A.SeparatesPoints := by
    intro z z' hne
    have hex : ∃ c : C, (z c).val ≠ (z' c).val := by
      by_contra! hn
      apply hne
      funext c
      exact Subtype.ext (hn c)
    obtain ⟨c, hc⟩ := hex
    refine ⟨(cubeCoordinate c : ColorCube C → ℝ), ?_, hc⟩
    exact ⟨cubeCoordinate c, Algebra.subset_adjoin ⟨c, rfl⟩, rfl⟩
  have hcontinuous : Continuous (fun z : ColorCube C =>
      maxScore (fun c z => (z c).val) z) := by
    unfold maxScore
    apply Continuous.finset_sup'_apply
    intro o _
    cases o with
    | none => exact continuous_const
    | some c => exact (cubeCoordinate c).continuous
  obtain ⟨g, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
      (fun z : ColorCube C => maxScore (fun c z => (z c).val) z) hcontinuous η hη
  have hgrange : (g : ContinuousMap (ColorCube C) ℝ) ∈
      (MvPolynomial.aeval (R := ℝ) (cubeCoordinate (C := C))).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact g.property
  obtain ⟨P, hP⟩ := hgrange
  refine ⟨P, ?_⟩
  intro z
  have hev : (MvPolynomial.aeval (R := ℝ) (cubeCoordinate (C := C)) P) z =
      P.eval (fun c => (z c).val) :=
    MvPolynomial.comp_aeval_apply (cubeCoordinate (C := C))
      (ContinuousMap.evalAlgHom ℝ ℝ z) P
  have hz := hg z
  rw [← hP] at hz
  change ‖(MvPolynomial.aeval (R := ℝ) (cubeCoordinate (C := C)) P) z -
    maxScore (fun c z => (z c).val) z‖ < η at hz
  rw [hev] at hz
  simpa only [Real.norm_eq_abs] using hz

omit [Fintype X] [Fintype T] [Fintype E] in
theorem maxScore_mul (φ : C → X → ℝ) (a : ℝ) (ha : 0 ≤ a) (x : X) :
    maxScore (fun c x => a * φ c x) x = a * maxScore φ x := by
  classical
  unfold maxScore
  rw [Finset.mul₀_sup' ha]
  congr 1
  funext o
  cases o <;> simp [optionScore]

theorem scalarCorrelation_mul (w ν F : X → ℝ) (a : ℝ) :
    scalarCorrelation w ν (fun x => a * F x) = a * scalarCorrelation w ν F := by
  unfold scalarCorrelation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The polynomial and its length/coefficient bounds are fixed before the tests. -/
theorem normalized_max_correlation_bound (w ν : X → ℝ) (test : T → X → ℝ)
    (β : C × T → ℝ) (htest : ∀ t x, |test t x| ≤ 1)
    (hβ : (∑ j, |β j|) ≤ 1) (hw : ∀ x, 0 ≤ w x) (hν : ∀ x, 0 ≤ ν x)
    (η τ : ℝ) (hτ : 0 ≤ τ) (P : MvPolynomial C ℝ)
    (expansion : PolynomialExpansion.Expansion P)
    (happrox : ∀ z : ColorCube C,
      |P.eval (fun c => (z c).val) - maxScore (fun c z => (z c).val) z| < η)
    (hproducts : ∀ raw : List T, raw.length ≤ expansion.degreeBound →
      |scalarCorrelation w ν (productTest test raw)| ≤ τ) :
    |scalarCorrelation w ν (maxScore (testCombination test β))| ≤
      τ * expansion.coefficientBound + η * ∑ x, w x * (ν x + 1) := by
  classical
  have hrows : ∀ c, (∑ t, |β (c, t)|) ≤ 1 := by
    intro c
    apply le_trans _ hβ
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun a : C => ∑ t : T, |β (a, t)|)
      (fun a _ => Finset.sum_nonneg fun t _ => abs_nonneg _) (Finset.mem_univ c)
  have hpoly : |scalarCorrelation w ν
      (polynomialTest (testCombination test β) expansion.coefficient expansion.factors)| ≤
      τ * expansion.coefficientBound := by
    apply (polynomial_correlation_bound w ν (testCombination test β)
      expansion.coefficient expansion.factors τ ?_).trans
      (mul_le_mul_of_nonneg_left expansion.coefficient_sum_le hτ)
    intro e
    have hh := combination_product_correlation_bound w ν test β hrows
      expansion.degreeBound τ hτ hproducts (expansion.factors e) []
      (by simpa using expansion.length_le e)
    have heq : combinationProduct test β (expansion.factors e) [] =
        productTest (testCombination test β) (expansion.factors e) := by
      funext x
      simp [combinationProduct, productTest]
    rwa [heq] at hh
  apply correlation_approximation_bound w ν _ _ η _ hw hν _ hpoly
  intro x
  let z : ColorCube C := fun c =>
    ⟨testCombination test β c x, abs_le.mp (testCombination_abs_le_one test β htest hβ c x)⟩
  have hz := (happrox z).le
  have hev := expansion.evaluation (fun c => testCombination test β c x)
  change |P.eval (fun c => testCombination test β c x) -
    maxScore (testCombination test β) x| ≤ η at hz
  rw [hev, abs_sub_comm] at hz
  exact hz

/-- Positive homogeneity removes normalization from the separating coefficients. -/
theorem max_correlation_of_normalized (w ν : X → ℝ) (test : T → X → ℝ)
    (ε : ℝ) (hnorm : ∀ β : C × T → ℝ, (∑ j, |β j|) ≤ 1 →
      |scalarCorrelation w ν (maxScore (testCombination test β))| ≤ ε)
    (β : C × T → ℝ) :
    scalarCorrelation w ν (maxScore (testCombination test β)) ≤ ε * ∑ j, |β j| := by
  classical
  let S : ℝ := ∑ j, |β j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  by_cases hzero : S = 0
  · have hb : ∀ j, β j = 0 := by
      intro j
      apply abs_eq_zero.mp
      apply le_antisymm _ (abs_nonneg _)
      have hh := Finset.single_le_sum (f := fun j => |β j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ j)
      exact hh.trans (by simpa only [← hzero] using (le_refl S))
    have hm : maxScore (testCombination test β) = fun _ => 0 := by
      funext x
      have ho : optionScore (testCombination test β) x = fun _ => 0 := by
        funext o
        cases o <;> simp [optionScore, testCombination, hb]
      unfold maxScore
      rw [ho]
      simp
    rw [hm]
    simp [scalarCorrelation, ← show S = ∑ j, |β j| from rfl, hzero]
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    let β' : C × T → ℝ := fun j => β j / S
    have hb' : (∑ j, |β' j|) ≤ 1 := by
      simp only [β', abs_div, abs_of_nonneg hS, ← Finset.sum_div]
      change S / S ≤ 1
      rw [div_self hzero]
    have hc := hnorm β' hb'
    have hcombo : testCombination test β = fun c x => S * testCombination test β' c x := by
      funext c x
      unfold testCombination
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      dsimp [β']
      field_simp
    have hm : maxScore (testCombination test β) =
        fun x => S * maxScore (testCombination test β') x := by
      rw [hcombo]
      funext x
      exact maxScore_mul _ S hS x
    rw [hm, scalarCorrelation_mul]
    calc
      _ ≤ S * |scalarCorrelation w ν (maxScore (testCombination test β'))| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hS
      _ ≤ S * ε := mul_le_mul_of_nonneg_left hc hS
      _ = _ := by dsimp [S]; ring

omit [Fintype X] [Fintype T] [Fintype E] in
/--
Finite product accuracy sufficient for every finite space and every test list.
The witnesses are chosen from the universal color-cube polynomial, before the
space, majorant, test family, or separating coefficient array is supplied.
-/
theorem exists_product_accuracy (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ {Y : Type u} [Fintype Y] {V : Type v} [Fintype V]
        (w ν : Y → ℝ) (test : V → Y → ℝ),
        (∀ y, 0 ≤ w y) → (∀ y, 0 ≤ ν y) →
        (∑ y, w y * (ν y + 1)) ≤ M → (∀ t y, |test t y| ≤ 1) →
        (∀ raw : List V, raw.length ≤ K →
          |scalarCorrelation w ν (productTest test raw)| ≤ τ) →
        ∀ β : C × V → ℝ,
          scalarCorrelation w ν (maxScore (testCombination test β)) ≤ ε * ∑ j, |β j| := by
  classical
  let η : ℝ := ε / (2 * (M + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨P, hP⟩ := exists_universal_max_polynomial (C := C) η hη
  obtain ⟨expansion⟩ := PolynomialExpansion.exists_expansion P
  let τ : ℝ := ε / (2 * (expansion.coefficientBound + 1))
  have hB := expansion.coefficientBound_nonneg
  have hτ : 0 < τ := by dsimp [τ]; positivity
  refine ⟨expansion.degreeBound, τ, hτ, ?_⟩
  intro Y _ V _ w ν test hw hν hmass htest hproducts β
  apply max_correlation_of_normalized w ν test ε _ β
  intro γ hγ
  have hh := normalized_max_correlation_bound w ν test γ htest hγ hw hν
    η τ hτ.le P expansion hP hproducts
  have heqη : η * (2 * (M + 1)) = ε := by
    dsimp [η]
    exact div_mul_cancel₀ _ (by positivity)
  have heqτ : τ * (2 * (expansion.coefficientBound + 1)) = ε := by
    dsimp [τ]
    exact div_mul_cancel₀ _ (by positivity)
  have hm := mul_le_mul_of_nonneg_left hmass hη.le
  nlinarith

omit [Fintype T] [Fintype E] in
/--
One coherent simplex model for an arbitrary family of bounded tests, from
fixed-length product orthogonality. The proof includes polynomial approximation,
normalization, separation and finite-intersection compactness.
-/
theorem exists_coherent_model_from_products {U : Type v}
    (w ν : X → ℝ) (test : U → X → ℝ) (p : X × C → ℝ)
    (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε)
    (hw : ∀ x, 0 ≤ w x) (hν : ∀ x, 0 ≤ ν x)
    (hmass : (∑ x, w x * (ν x + 1)) ≤ M) (htest : ∀ t x, |test t x| ≤ 1)
    (hp : ∀ j, 0 ≤ p j) (hmajor : ∀ x, ∑ c, p (x, c) ≤ ν x) :
    ∃ K : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ((∀ raw : List U, raw.length ≤ K →
        |scalarCorrelation w ν (productTest test raw)| ≤ τ) →
        ∃ h ∈ (simplex : Set (X × C → ℝ)),
          ∀ c t, |(∑ x, w x * p (x, c) * test t x) -
            ∑ x, w x * h (x, c) * test t x| ≤ ε) := by
  classical
  obtain ⟨K, τ, hτ, hcontrol⟩ := exists_product_accuracy (C := C) M ε hM hε
  refine ⟨K, τ, hτ, ?_⟩
  intro hproducts
  apply exists_model_of_finite_models w test
    (fun j : C × U => ∑ x, w x * p (x, j.1) * test j.2 x) ε
  intro s
  have hsproducts : ∀ raw : List s, raw.length ≤ K →
      |scalarCorrelation w ν (productTest (fun t : s => test t) raw)| ≤ τ := by
    intro raw hlen
    have hh := hproducts (raw.map Subtype.val) (by simpa using hlen)
    have heq : productTest test (raw.map Subtype.val) =
        productTest (fun t : s => test t) raw := by
      funext x
      simp only [productTest, List.map_map, Function.comp_def]
    rwa [heq] at hh
  obtain ⟨h, hh, hm⟩ := exists_coherent_model_of_max_correlation w ν
    (fun t : s => test t) p ε hε.le hw hp hmajor
    (hcontrol w ν (fun t : s => test t) hw hν hmass (fun t => htest t) hsproducts)
  refine ⟨h, hh, ?_⟩
  intro c t ht
  exact hm (c, ⟨t, ht⟩)

end PrimeLattice.Coherent
